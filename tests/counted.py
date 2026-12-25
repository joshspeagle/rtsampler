# SPDX-License-Identifier: MIT
"""A model that counts the gradients that a sampler evaluates."""

import jax
import jax.numpy as jnp
import numpy as np


def count_gradients(model):
    """Return the model and a list whose only entry counts datum-gradients.

    A batch counts its size and a gradient of the loss counts N. Values of the
    loss without a gradient do not count. The product of the Hessian with a
    vector is the derivative of a gradient and counts 2 N.
    """
    count = [0]

    def counting(vector, n_gradients, *others):
        """Return the vector after its use has been counted."""

        def add(n_new, first):
            def zeros(first, *_):
                # Under vmap the callback receives the entries of all elements.
                count[0] += n_new * np.size(first)
                return np.zeros_like(first)

            shape = jax.ShapeDtypeStruct((), vector.dtype)
            return jax.pure_callback(
                zeros, shape, first, *others, vmap_method="broadcast_all"
            )

        @jax.custom_jvp
        def zero(first):
            return add(n_gradients, first)

        @zero.defjvp
        def _(values, changes):
            return jnp.zeros_like(values[0]), add(2 * n_gradients, changes[0])

        return vector + zero(vector[0])

    @jax.custom_vjp
    def loss(x):
        return model.loss(x)

    def forward(x):
        return jax.value_and_grad(model.loss)(counting(x, model.n_data))

    def batch(x, indices):
        x = counting(x, indices.shape[0], indices[0])
        return model.batch(x, indices)

    loss.defvjp(forward, _backward)
    return model._replace(loss=loss, batch=batch), count


def _backward(gradient, cotangent):
    return (cotangent * gradient,)
