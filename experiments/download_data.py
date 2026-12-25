"""Download and cache the public datasets used by the paper experiments.

Run from the repository root after installing the ``experiments`` extra:

    python experiments/download_data.py

Three datasets are fetched on demand by scikit-learn and cached locally in
scikit-learn's data cache: California Housing, Forest Covertype, and Amazon
Employee Access (OpenML dataset 46905). All remaining benchmark datasets ship
directly with scikit-learn and statsmodels and are smoke-checked below.
"""

from __future__ import annotations

from sklearn import datasets
import statsmodels.api as sm


def main() -> None:
    """Fetch external datasets and verify bundled benchmark loaders."""
    print("Checking external datasets (downloading if not cached)...")
    housing = datasets.fetch_california_housing()
    print(f"  California Housing: {housing.data.shape[0]} rows, {housing.data.shape[1]} features")

    covtype = datasets.fetch_covtype()
    print(f"  Forest Covertype:   {covtype.data.shape[0]} rows, {covtype.data.shape[1]} features")

    amazon = datasets.fetch_openml(data_id=46905, as_frame=True, parser="auto")
    print(f"  Amazon Access:      {amazon.frame.shape[0]} rows, {amazon.frame.shape[1]} columns")

    print("Checking bundled datasets...")
    diabetes = datasets.load_diabetes(scaled=False)
    print(f"  Diabetes:           {diabetes.data.shape[0]} rows, {diabetes.data.shape[1]} features")

    cancer = datasets.load_breast_cancer()
    print(f"  Breast Cancer:      {cancer.data.shape[0]} rows, {cancer.data.shape[1]} features")

    digits = datasets.load_digits()
    print(f"  Digits (8x8):       {digits.data.shape[0]} rows, {digits.data.shape[1]} features")

    randhie = sm.datasets.randhie.load_pandas()
    print(f"  RAND Doctor Visits: {len(randhie.endog)} rows, {randhie.exog.shape[1]} features")

    fair = sm.datasets.fair.load_pandas().data
    print(f"  Fair Affairs:       {len(fair)} rows, {fair.shape[1]} columns")

    print("All datasets are ready.")


if __name__ == "__main__":
    main()
