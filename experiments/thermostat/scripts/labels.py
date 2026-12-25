"""Standardized names and order of the eleven benchmark posteriors (Paper 2)."""

from __future__ import annotations

# Key in the data files -> standardized display name matching manuscript prose.
ROWS = (
    ("gauss_unequal", "Gaussian, unequal noise"),
    ("gauss_rare", "Gaussian, rare outliers"),
    ("diabetes", "Linear, Diabetes"),
    ("housing", "Linear, California Housing"),
    ("wide", "Linear, simulated"),
    ("housing_student", "Student-$t$, California Housing"),
    ("doctor", "Poisson, Doctor Visits"),
    ("cancer", "Logistic, Breast Cancer"),
    ("binary", "Logistic, 200D simulated"),
    ("covertype", "Logistic, Forest Covertype"),
    ("amazon", "Hierarchical, Amazon Access"),
)

# Name of each posterior in the macros of the numbers.
SHORT = {
    "gauss_unequal": "Unequal",
    "gauss_rare": "Rare",
    "diabetes": "Diabetes",
    "housing": "House",
    "wide": "Wide",
    "housing_student": "Student",
    "doctor": "Doctor",
    "cancer": "Tumors",
    "binary": "Binary",
    "covertype": "Cover",
    "amazon": "Access",
}
NUMBERS = "zero one two three four five six seven eight nine ten eleven".split()
"""Words for the numbers of posteriors."""


def count(number: int) -> str:
    """Write a count with commas between the thousands."""
    return f"{number:,}"
