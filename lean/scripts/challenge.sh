#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
{
  cat Statements.lean
  printf '\nnamespace Barrier\n'
  for t in A B D E; do
    printf 'theorem Theorem%s : Theorem%s_statement := by sorry\n' "$t" "$t"
  done
  for t in Nonvacuity Nontriviality; do
    printf "theorem %s : %s_statement := by sorry\n" "$t" "$t"
  done
  printf 'end Barrier\n'
} > Challenge.lean
