#!/bin/bash
# Builds the driver with the unmodified raytrace.c and raytrace.h of the
# published code (commit 0184db2, Apache License 2.0, see their headers).
cd "$(dirname "$0")" || exit 1
flags="-m64 -D_LARGEFILE_SOURCE -D_LARGEFILE64_SOURCE -D_FILE_OFFSET_BITS=64 -D_DEFAULT_SOURCE -D_POSIX_SOURCE -D_POSIX_C_SOURCE=200809L -D_DARWIN_C_SOURCE -Wall -fno-math-errno -std=c99 -O3"
fast="-march=native -fassociative-math -fno-signed-zeros -fno-trapping-math"
gcc ubdriver.c raytrace.c -I. $flags $fast -DBUILD_TAG='"fast"' -o ubdriver -lm
