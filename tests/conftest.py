# SPDX-License-Identifier: MIT
"""Settings that all tests share: 64-bit numbers on the CPU."""

import jax

jax.config.update("jax_platforms", "cpu")
jax.config.update("jax_enable_x64", True)
