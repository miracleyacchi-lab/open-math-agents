/- SPDX-License-Identifier: Apache-2.0 -/
import ForestCore
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Associated

/-!
A complete binary-source forest, with exact source and successor
factorizations. The graph fields include strict descent and unique ordinary
parents. Every ordinary prime appears once as a node, and exact factorizations
use finite sets rather than multisets, so ordinary multiplicities are one.
The stopping primes are 2 and 5.
-/

open scoped BigOperators
open Erdos1052Forest

namespace Erdos1052Phase3

structure BinarySource (a : ℕ) extends NatForest where
  prime : ∀ p ∈ nodes, p.Prime
  ne_two : ∀ p ∈ nodes, p ≠ 2
  ne_five : ∀ p ∈ nodes, p ≠ 5
  c : ℕ
  source_eq : 2^a+1 = 5^c * ∏ q ∈ toNatForest.roots, q
  h : ℕ → ℕ
  t : ℕ → ℕ
  hpos : ∀ p ∈ nodes, 0 < h p
  node_eq : ∀ p ∈ nodes, p+1 = 2^(h p)*5^(t p)*∏ q ∈ children p, q

namespace BinarySource

abbrev roots {a : ℕ} (F : BinarySource a) : Finset ℕ := F.toNatForest.roots
abbrev leaves {a : ℕ} (F : BinarySource a) : Finset ℕ := F.toNatForest.leaves

theorem root_mem_nodes {a p : ℕ} (F : BinarySource a) (hp : p ∈ F.roots) :
    p ∈ F.nodes := (Finset.mem_filter.mp hp).1

theorem prime_dvd_product_mem {q : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime) (hd : q ∣ ∏ p ∈ S, p) :
    q ∈ S := by
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hq (hS p hp)).mp hqp
  exact he ▸ hp

theorem source_prime_mem {a q : ℕ} (F : BinarySource a)
    (hq : q.Prime) (hq5 : q ≠ 5) (hd : q ∣ 2^a+1) :
    q ∈ F.roots := by
  rw [F.source_eq] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · have he : q = 5 :=
      (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h)
    exact False.elim (hq5 he)
  · exact prime_dvd_product_mem hq (fun p hp => F.prime p (F.root_mem_nodes hp)) h

theorem child_prime_mem {a p q : ℕ} (F : BinarySource a) (hp : p ∈ F.nodes)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hd : q ∣ p+1) :
    q ∈ F.children p := by
  rw [F.node_eq p hp] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h2 | h5
    · have he : q = 2 :=
        (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
      exact False.elim (hq2 he)
    · have he : q = 5 :=
        (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h5)
      exact False.elim (hq5 he)
  · exact prime_dvd_product_mem hq
      (fun q hq => F.prime q (F.children_mem hp hq)) h

/-- In a unary successor, every nontrivial divisor prime to the stopping
primes is the unique ordinary child. This is derived from the exact node
factorization and the actual child-cardinality bound. -/
theorem unary_divisor_mem {a p q : ℕ} (F : BinarySource a) (hp : p ∈ F.nodes)
    (hc : (F.children p).card ≤ 1) (hq : 1 < q) (hodd : Odd q)
    (hfive : ¬ 5 ∣ q) (hd : q ∣ p+1) : q ∈ F.nodes := by
  have h2 : q.Coprime 2 := hodd.coprime_two_right
  have h5 : q.Coprime 5 :=
    ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hfive).symm
  have hstop : q.Coprime (2^(F.h p)*5^(F.t p)) :=
    (h2.pow_right _).mul_right (h5.pow_right _)
  rw [F.node_eq p hp] at hd
  have hprod : q ∣ ∏ r ∈ F.children p, r :=
    hstop.dvd_of_dvd_mul_left hd
  by_cases hempty : F.children p = ∅
  · simp only [hempty, Finset.prod_empty] at hprod
    have := Nat.le_of_dvd (by decide : 0 < 1) hprod
    omega
  · have hcardpos : 0 < (F.children p).card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr hempty)
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (show (F.children p).card = 1 by omega)
    have hrmem : r ∈ F.children p := by rw [hr]; simp
    have hrnode := F.children_mem hp hrmem
    rw [hr, Finset.prod_singleton] at hprod
    rcases (Nat.dvd_prime (F.prime r hrnode)).mp hprod with h | h
    · omega
    · exact h ▸ hrnode

end BinarySource
end Erdos1052Phase3

