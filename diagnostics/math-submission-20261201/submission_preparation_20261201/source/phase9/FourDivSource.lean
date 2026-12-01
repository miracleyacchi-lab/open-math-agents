/- SPDX-License-Identifier: Apache-2.0 -/
import OddSource
import SourceModEight

/-!
# Excluding binary exponents divisible by four with at most two leaves

The singleton-root case deletes its root and applies the already proved
odd-source theorem to the actual resulting forest. The two-root case uses
the proved root/leaf count identity to make every vertex unary.
-/

open scoped BigOperators
open Erdos1052Forest

namespace Erdos1052Phase3
namespace BinarySource

theorem root_dvd_source {a q : ℕ} (F : BinarySource a) (hq : q ∈ F.roots) :
    q ∣ 2^a+1 := by
  rw [F.source_eq]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq) _

theorem root_mod_eight_of_four_dvd {a q : ℕ} (F : BinarySource a)
    (ha : 4 ∣ a) (hq : q ∈ F.roots) : q % 8 = 1 := by
  have hqn := F.root_mem_nodes hq
  exact source_prime_mod_eight (F.prime q hqn) (F.ne_two q hqn) ha
    (F.root_dvd_source hq)

theorem source_c_eq_zero_of_four_dvd {a : ℕ} (F : BinarySource a)
    (ha : 4 ∣ a) : F.c = 0 := by
  have ha4 := Nat.dvd_iff_mod_eq_zero.mp ha
  have hpow := two_pow_mod_five a
  rw [ha4] at hpow
  norm_num at hpow
  by_contra hc
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hc
  have h := congrArg (fun n : ℕ => n % 5) F.source_eq
  rw [hk, pow_succ] at h
  norm_num [Nat.add_mod, Nat.mul_mod, hpow] at h

theorem node_h_eq_one_of_mod_four {a p : ℕ} (F : BinarySource a)
    (hp : p ∈ F.nodes) (h4 : (p+1) % 4 = 2) : F.h p = 1 := by
  have hpos := F.hpos p hp
  by_contra hne
  have hge : 2 ≤ F.h p := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
  have h := congrArg (fun n : ℕ => n % 4) (F.node_eq p hp)
  rw [hk, pow_add] at h
  norm_num [Nat.mul_mod] at h
  omega

/-- Removing a single complete binary root gives the binary source with
exponent one smaller. Its 5-exponent is the removed vertex's 5-exponent. -/
def delete_single_binary_root {a : ℕ} (F : BinarySource a)
    (ha : 0 < a) (hc : F.c = 0) (g : ℕ) (hroots : F.roots = {g})
    (hh : F.h g = 1) : BinarySource (a-1) := by
  classical
  have hgr : g ∈ F.roots := by simp [hroots]
  have hgn := F.root_mem_nodes hgr
  have hsource : 2^a+1 = g := by simpa [hc, hroots] using F.source_eq
  have hpow : 2^a = 2 * 2^(a-1) := by
    have hexp : a = (a-1)+1 := by omega
    conv_lhs => rw [hexp, pow_succ]
    ring
  have hnewsource : 2^(a-1)+1 =
      5^(F.t g) * ∏ q ∈ F.children g, q := by
    have hn := F.node_eq g hgn
    rw [hh, pow_one] at hn
    nlinarith
  exact {
    toNatForest := F.toNatForest.eraseRoot g hgr
    prime := fun p hp => F.prime p (Finset.mem_erase.mp hp).2
    ne_two := fun p hp => F.ne_two p (Finset.mem_erase.mp hp).2
    ne_five := fun p hp => F.ne_five p (Finset.mem_erase.mp hp).2
    c := F.t g
    source_eq := by
      rw [F.toNatForest.eraseRoot_roots_of_singleton g hroots]
      exact hnewsource
    h := F.h
    t := F.t
    hpos := fun p hp => F.hpos p (Finset.mem_erase.mp hp).2
    node_eq := fun p hp => F.node_eq p (Finset.mem_erase.mp hp).2
  }

theorem delete_single_binary_root_leaves_le {a : ℕ} (F : BinarySource a)
    (ha : 0 < a) (hc : F.c = 0) (g : ℕ) (hroots : F.roots = {g})
    (hh : F.h g = 1) :
    (F.delete_single_binary_root ha hc g hroots hh).leaves.card ≤ F.leaves.card := by
  exact F.toNatForest.eraseRoot_leaves_card_le g (by simp [hroots])

theorem six_mul_five_pow_mod_eight (t : ℕ) : (6 * 5^t) % 8 = 6 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [pow_succ, show 6 * (5^t * 5) = (6*5^t)*5 by ring, Nat.mul_mod, ih]

theorem four_dvd_exponent_impossible_of_leaves_card_le_two {a : ℕ}
    (F : BinarySource a) (ha : 0 < a) (ha4 : 4 ∣ a)
    (hl : F.leaves.card ≤ 2) : False := by
  classical
  have hamod4 := Nat.dvd_iff_mod_eq_zero.mp ha4
  have halarge : 4 ≤ a := by omega
  have haeven : a % 2 = 0 := by omega
  have hc := F.source_c_eq_zero_of_four_dvd ha4
  have hs : 2^a+1 = ∏ q ∈ F.roots, q := by simpa [hc] using F.source_eq
  have hrootsle : F.roots.card ≤ 2 := F.toNatForest.card_roots_le_card_leaves.trans hl
  have hrootspos : 0 < F.roots.card := by
    by_contra! hz
    have he : F.roots = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [he, Finset.prod_empty] at hs
    have hp : 0 < 2^a := Nat.pow_pos (by decide)
    omega
  have hcases : F.roots.card = 1 ∨ F.roots.card = 2 := by omega
  rcases hcases with hcard1 | hcard2
  · obtain ⟨g, hroots⟩ := Finset.card_eq_one.mp hcard1
    have hgr : g ∈ F.roots := by simp [hroots]
    have hgn := F.root_mem_nodes hgr
    have hg8 := F.root_mod_eight_of_four_dvd ha4 hgr
    have hh := F.node_h_eq_one_of_mod_four hgn (by omega)
    let G := F.delete_single_binary_root ha hc g hroots hh
    have hGle : G.leaves.card ≤ 2 :=
      (F.delete_single_binary_root_leaves_le ha hc g hroots hh).trans hl
    have hodd : Odd (a-1) := by
      refine ⟨(a-1)/2, ?_⟩
      omega
    have he := G.odd_exponent_eq_one_of_leaves_card_le_two hodd hGle
    omega
  · have hpow3 := two_pow_mod_three a
    rw [haeven] at hpow3
    norm_num at hpow3
    have hseed3 : (2^a+1) % 3 = 2 := by simp [Nat.add_mod, hpow3]
    have hroot_nonzero : ∀ p ∈ F.roots, p % 3 ≠ 0 := by
      intro p hp hzero
      have hd := dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr hzero) (F.root_dvd_source hp)
      have hz := Nat.dvd_iff_mod_eq_zero.mp hd
      omega
    have hex : ∃ g ∈ F.roots, g % 3 = 2 := by
      by_contra! hn
      have h1 : ∀ g ∈ F.roots, g % 3 = 1 := by
        intro g hg
        have hz := hroot_nonzero g hg
        have h2 := hn g hg
        omega
      have hprod := prod_mod_eq_one F.roots 3 (by decide) h1
      rw [← hs] at hprod
      omega
    obtain ⟨g, hgr, hg3⟩ := hex
    have hgn := F.root_mem_nodes hgr
    have hg8 := F.root_mod_eight_of_four_dvd ha4 hgr
    have hh := F.node_h_eq_one_of_mod_four hgn (by omega)
    have h3child : 3 ∈ F.children g :=
      F.child_prime_mem hgn (by decide) (by decide) (by decide)
        (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
    have hunary := F.toNatForest.children_card_le_one_of_card_leaves_le_two hcard2 hl hgn
    have hchildren : F.children g = {3} := by
      ext q
      constructor
      · intro hq
        exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp hunary) q hq 3 h3child)
      · intro hq
        have he := Finset.mem_singleton.mp hq
        simpa [he] using h3child
    have hn := F.node_eq g hgn
    rw [hh, pow_one, hchildren, Finset.prod_singleton] at hn
    have hn' : g+1 = 6 * 5^(F.t g) := by nlinarith
    have hmod := congrArg (fun n : ℕ => n % 8) hn'
    rw [six_mul_five_pow_mod_eight] at hmod
    omega

end BinarySource
end Erdos1052Phase3
