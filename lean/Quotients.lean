module
public import Gap

/-! Least indices for the quotient problem. The local formula is used
as the definition of the arithmetic relation, with no geometric inputs. -/
@[expose] public section
namespace EDSBridge

variable {k n g p q r t m : ℕ}

/-- A nontrivial witness for the quotient k. -/
def Witness (k n : ℕ) : Prop := n ≠ 0 ∧ ∃ g, 1 < g ∧ n = g*k ∧ HasDepth n g

/-- The first prime where the successor divides k or exceeds the upper
Hasse endpoint. -/
def Stop (k p : ℕ) : Prop :=
  p.Prime ∧ (∀ r s, Consecutive r s → r < p → ¬s ∣ k ∧ s ≤ upper r) ∧
    ∃ q, Consecutive p q ∧ (q ∣ k ∨ upper p < q)

/-- Odd quotients require an additional factor of eight in the lcm. -/
def dyadic (k : ℕ) : ℕ := if 2 ∣ k then 1 else 8

def candidate (k p : ℕ) : ℕ := Nat.lcm k (Nat.lcm (J (upper p)) (dyadic k))

theorem last_prime_below (ht : 2 < t) :
    ∃ r, r.Prime ∧ r < t ∧ ∀ s : ℕ, s.Prime → s < t → s ≤ r := by
  let S := (Finset.range t).filter Nat.Prime
  have hS : S.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, Nat.prime_two⟩⟩
  obtain ⟨hm, hp⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
  exact ⟨S.max' hS, hp, Finset.mem_range.mp hm, fun s hs hlt =>
    Finset.le_max' S s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hs⟩)⟩

theorem previous_prime (hq : q.Prime) (h2 : 2 < q) : ∃ p, Consecutive p q := by
  obtain ⟨p, hp, hlt, hmax⟩ := last_prime_below h2
  refine ⟨p, hp, hq, hlt, ?_⟩
  intro r hr hpr
  by_contra! h
  have := hmax r hr h
  omega

theorem Stop.avoids (hs : Stop k p) (hr : r.Prime) (h2 : 2 < r) (hl : r ≤ p) : ¬r ∣ k := by
  obtain ⟨t, ht⟩ := previous_prime hr h2
  exact (hs.2.1 t r ht (ht.2.2.1.trans_le hl)).1

theorem stop_exists (hq : q.Prime) (h2 : 2 < q) (hd : q ∣ k) : ∃ p, Stop k p := by
  classical
  obtain ⟨r, hr⟩ := previous_prime hq h2
  have ex : ∃ p, ∃ s, Consecutive p s ∧ (s ∣ k ∨ upper p < s) := ⟨r, q, hr, Or.inl hd⟩
  obtain ⟨s, hs, _⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, hs.1, ?_, Nat.find_spec ex⟩
  intro a b hab hlt
  have hno := Nat.find_min ex hlt
  exact ⟨fun h => hno ⟨b, hab, Or.inl h⟩, le_of_not_gt fun h => hno ⟨b, hab, Or.inr h⟩⟩

theorem Witness.prefix_from (hw : Witness k n) (hp0 : p.Prime)
    (avoid : ∀ r : ℕ, r.Prime → 2 < r → r ≤ p → ¬r ∣ k)
    (progress : ∀ r s, Consecutive r s → r < p → s ≤ upper r) (hm : 0 < m)
    (hu : m ≤ upper p) : m ∣ n := by
  obtain ⟨_, g, hg, hmul, h⟩ := hw
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hl : m ≤ 5
    · have hsmall : ∀ a : ℕ, a < 6 → 0 < a → a ∣ 60 := by decide
      exact dvd_trans (hsmall m (by omega) hm) (h.sixty hg)
    have hp := hp0.two_le
    obtain ⟨r, hr, hlt, hmax⟩ := last_prime_below (t := min (p+1) m) (by omega)
    have hrp : r ≤ p := by omega
    have hru : m ≤ upper r := by
      by_cases he : r = p
      · rwa [he]
      obtain ⟨s, hcs⟩ := consecutive_exists hr
      have hsp := hcs.2.2.2 p hp0 (by omega)
      have hsu := progress _ _ hcs (by omega)
      by_contra! hx
      exact (Nat.not_le_of_gt hcs.2.2.1) (hmax s hcs.2.1 (by omega))
    have hr2 : 2 < r := by
      have := hr.two_le
      by_contra! hn
      rw [show r = 2 by omega, upper_two] at hru
      omega
    have hrd := ih r (by omega) hr.pos (by omega)
    have hrg := (hr.dvd_mul.mp (hmul ▸ hrd : r ∣ g*k)).resolve_right (avoid _ hr hr2 hrp)
    exact h.covers hr hrg m ⟨hm, hru, by omega⟩

theorem Witness.prefix (hw : Witness k n) (hs : Stop k p) (hm : 0 < m)
    (hu : m ≤ upper p) : m ∣ n :=
  hw.prefix_from hs.1 (fun _ => hs.avoids) (fun r s hc hl => (hs.2.1 r s hc hl).2) hm hu

theorem Witness.forces_J (hw : Witness k n) (hs : Stop k p) : J (upper p) ∣ n := by
  apply Finset.lcm_dvd
  intro m hm
  exact hw.prefix hs (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2

theorem Witness.covers_two (hw : Witness k n) : Covers 2 n := by
  obtain ⟨_, g, hg, _, h⟩ := hw
  intro m hm
  have hu := hm.2.1
  rw [upper_two] at hu
  have hsmall : ∀ a : ℕ, a < 6 → 0 < a → a ∣ 60 := by decide
  exact dvd_trans (hsmall m (by omega) hm.1) (h.sixty hg)

theorem Witness.two_rule (hw : Witness k n) :
    (2 ∣ k → n.factorization 2 = 2 ∧ k.factorization 2 = 1) ∧ (¬2 ∣ k → 8 ∣ n) := by
  classical
  have hc := hw.covers_two
  obtain ⟨hn, g, _, hmul, h⟩ := hw
  have hk := right_ne_zero_of_mul (hmul ▸ hn : g*k ≠ 0)
  have ha : n.factorization 2 = g.factorization 2 + k.factorization 2 := by
    rw [hmul, Nat.factorization_mul h.1 hk, Finsupp.add_apply]
  have hv := (four_dvd_iff hn).mp (covers_four hc)
  rw [h.2 _ Nat.prime_two, depth, ite_eq_left hc] at ha
  constructor
  · intro hd
    have := Nat.prime_two.factorization_pos_of_dvd hk hd
    split at ha <;> omega
  · intro hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd] at ha
    apply (eight_dvd_iff hn).mpr
    split at ha <;> omega

theorem Witness.forces_candidate (hw : Witness k n) (hs : Stop k p) : candidate k p ∣ n := by
  have hj := hw.forces_J hs
  have hd : dyadic k ∣ n := by
    unfold dyadic
    split
    · exact one_dvd _
    · exact hw.two_rule.2 (by assumption)
  obtain ⟨_, g, _, he, _⟩ := hw
  exact Nat.lcm_dvd (he ▸ dvd_mul_left k g) (Nat.lcm_dvd hj hd)

theorem Witness.above (hw : Witness k n) (hs : Stop k p) (hr : r.Prime)
    (hlt : p < r) (hu : r ≤ upper p) : r ∣ k := by
  obtain ⟨q, hq, hstop⟩ := hs.2.2
  have hqr := hq.2.2.2 r hr hlt
  have hqk := hstop.resolve_right (by omega)
  have hrn := hw.prefix hs hr.pos hu
  by_contra hno
  obtain ⟨hn, g, _, hmul, h⟩ := hw
  have hrg := (hr.dvd_mul.mp (hmul ▸ hrn : r ∣ g*k)).resolve_right hno
  have hc : Covers q n := by
    intro m hm
    by_cases hlow : m ≤ upper p
    · exact Witness.prefix ⟨hn, g, by assumption, hmul, h⟩ hs hm.1 hlow
    · exact h.covers hr hrg m ⟨hm.1, hm.2.1.trans (upper_monotone hqr), by omega⟩
  have hp2 := hs.1.two_le
  have hltq := hq.2.2.1
  exact h.retains hn hmul hq.2.1 hc (by omega) hqk

theorem candidate_nonzero (hk : k ≠ 0) (p : ℕ) : candidate k p ≠ 0 := by
  apply Nat.lcm_ne_zero hk
  apply Nat.lcm_ne_zero (J_ne_zero _)
  unfold dyadic
  split <;> decide

theorem candidate_covers (hr : r ≤ p) : Covers r (candidate k p) := by
  intro m hm
  exact dvd_trans (small_dvd_J hm.1 (hm.2.1.trans (upper_monotone hr)))
    (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))

theorem Witness.large_factor (hw : Witness k n) (hs : Stop k p) (hr : r.Prime)
    (hlt : p < r) (hd : r ∣ candidate k p) : r ∣ k := by
  rcases hr.dvd_mul.mp (dvd_trans hd (Nat.lcm_dvd_mul _ _)) with h | h
  · exact h
  rcases hr.dvd_mul.mp (dvd_trans h (Nat.lcm_dvd_mul _ _)) with hj | h2
  · exact hw.above hs hr hlt ((prime_dvd_J_iff hr).mp hj)
  · have h8 : dyadic k ∣ 8 := by unfold dyadic; split <;> decide
    have hr2 := hr.dvd_of_dvd_pow (n := 3) (m := 2) (dvd_trans h2 h8)
    have := Nat.le_of_dvd (by decide) hr2
    have := hs.1.two_le
    omega

theorem Witness.candidate_depth (hw : Witness k n) (hs : Stop k p)
    (he : candidate k p = g*k) : HasDepth (candidate k p) g := by
  classical
  have hdiv := hw.forces_candidate hs
  have hk : k ≠ 0 := by
    obtain ⟨hn, a, _, ha, _⟩ := hw
    exact right_ne_zero_of_mul (ha ▸ hn : a*k ≠ 0)
  have hm := candidate_nonzero hk p
  have hg := left_ne_zero_of_mul (he ▸ hm : g*k ≠ 0)
  refine ⟨hg, ?_⟩
  intro r hr
  have hsum : (candidate k p).factorization r = g.factorization r + k.factorization r := by
    rw [he, Nat.factorization_mul hg hk, Finsupp.add_apply]
  by_cases hsmall : r ≤ p
  · have hc : Covers r (candidate k p) := candidate_covers hsmall
    rw [depth, ite_eq_left hc]
    by_cases hr2 : r = 2
    · subst r
      by_cases h2k : 2 ∣ k
      · obtain ⟨hn2, hk2⟩ := hw.two_rule.1 h2k
        have hl := (Nat.factorization_prime_le_iff_dvd hm hw.1).mpr hdiv 2 Nat.prime_two
        have hu := (four_dvd_iff hm).mp (covers_four hc)
        split <;> omega
      · have h8 : 8 ∣ candidate k p := by
          have hd : dyadic k = 8 := by simp [dyadic, h2k]
          exact dvd_trans (show 8 ∣ dyadic k by rw [hd])
            (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))
        have := (eight_dvd_iff hm).mp h8
        rw [Nat.factorization_eq_zero_of_not_dvd h2k] at hsum
        split <;> omega
    · have h2 := hr.two_le
      rw [Nat.factorization_eq_zero_of_not_dvd (hs.avoids hr (by omega) hsmall)] at hsum
      simp [hr2, hsum]
  · have hlarge := hw.large_factor hs hr (by omega)
    obtain ⟨hn, a, _, ha, h⟩ := hw
    have hp2 := hs.1.two_le
    have hg0 : ¬r ∣ g := by
      intro hrg
      have hrc := dvd_trans hrg (he ▸ dvd_mul_right g k : g ∣ candidate k p)
      have hga : g ∣ a := (Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero hk)).mp
        (by rw [← he, ← ha]; exact hdiv)
      exact h.retains hn ha hr (h.covers hr (dvd_trans hrg hga)) (by omega) (hlarge hrc)
    have hnoc : ¬Covers r (candidate k p) := by
      intro hc
      have hcn : Covers r n := fun m hm' => dvd_trans (hc m hm') hdiv
      exact h.retains hn ha hr hcn (by omega) (hlarge (covers_prime hr hc))
    rw [Nat.factorization_eq_zero_of_not_dvd hg0, depth, ite_eq_right hnoc]

theorem Witness.candidate_works (hw : Witness k n) (hs : Stop k p) :
    Witness k (candidate k p) := by
  have hk : k ≠ 0 := by
    obtain ⟨hn, a, _, ha, _⟩ := hw
    exact right_ne_zero_of_mul (ha ▸ hn : a*k ≠ 0)
  have hm := candidate_nonzero hk p
  obtain ⟨g, he⟩ := (Nat.dvd_lcm_left k (Nat.lcm (J (upper p)) (dyadic k)))
  rw [mul_comm] at he
  have h := hw.candidate_depth hs he
  refine ⟨hm, g, ?_, he, h⟩
  have hc : Covers 2 (candidate k p) := candidate_covers hs.1.two_le
  have h4 := (four_dvd_iff hm).mp (covers_four hc)
  have hv : 0 < g.factorization 2 := by
    classical
    rw [h.2 _ Nat.prime_two, depth, ite_eq_left hc]
    split <;> omega
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) (Nat.dvd_of_factorization_pos hv.ne')

/-- Testing a single explicit integer decides the existence of a witness
whenever the stopping condition is available. -/
theorem candidate_iff (hs : Stop k p) :
    (∃ n, Witness k n) ↔ Witness k (candidate k p) :=
  ⟨by rintro ⟨_, hw⟩; exact hw.candidate_works hs, fun hw => ⟨_, hw⟩⟩

theorem least_candidate (hs : Stop k p) (hex : ∃ n, Witness k n) :
    IsLeast {n | Witness k n} (candidate k p) := by
  refine ⟨(candidate_iff hs).mp hex, ?_⟩
  intro n hw
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hw.1) (Witness.forces_candidate hw hs)

/-- Every positive index has a nonzero arithmetic divisor with the prescribed
depths. This uses finite support and does not require the existence of curves. -/
theorem hasDepth_exists (hn : n ≠ 0) : ∃ g, HasDepth n g := by
  classical
  have hs : ∀ r : ℕ, depth r n ≠ 0 → r ∈ n.factorization.support := by
    intro r hr
    exact Finsupp.mem_support_iff.mpr (by have := depth_le r n; omega)
  let f := Finsupp.onFinset n.factorization.support (fun r => depth r n) hs
  have hf : f ≤ n.factorization := by
    intro r
    simpa only [f, Finsupp.onFinset_apply] using depth_le r n
  have hd := Nat.prod_pow_dvd_of_le_factorization hf
  refine ⟨f.prod (· ^ ·), ?_, ?_⟩
  · exact (show f.prod (· ^ ·) ≠ 0 by
      intro hzero
      rw [hzero] at hd
      exact hn (zero_dvd_iff.mp hd))
  · intro r _
    rw [Nat.factorization_prod_pow_eq_self_of_le_factorization hf]
    exact Finsupp.onFinset_apply

theorem HasDepth.prime_iff_covers (h : HasDepth n g) (hn : n ≠ 0) (hp : p.Prime) :
    p ∣ g ↔ Covers p n := by
  classical
  refine ⟨h.covers hp, fun hc => ?_⟩
  have hv := hp.factorization_pos_of_dvd hn (covers_prime hp hc)
  apply Nat.dvd_of_factorization_pos
  rw [h.2 p hp, depth, ite_eq_left hc]
  split <;> omega

theorem HasDepth.nontrivial_iff (h : HasDepth n g) (hn : n ≠ 0) : 1 < g ↔ 60 ∣ n := by
  refine ⟨h.sixty, fun hd => ?_⟩
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero h.1)
  apply (h.prime_iff_covers hn Nat.prime_two).mpr
  intro m hm
  have hu := hm.2.1
  rw [upper_two] at hu
  have hsmall : ∀ a : ℕ, a < 6 → 0 < a → a ∣ 60 := by decide
  exact dvd_trans (hsmall m (by omega) hm.1) hd

theorem gap_stop (k : ℕ) (hc : Consecutive p q) (hg : upper p < q) :
    ∃ t, t ≤ p ∧ Stop k t := by
  classical
  have ex : ∃ a, ∃ b, Consecutive a b ∧ (b ∣ k ∨ upper a < b) := ⟨p, q, hc, Or.inr hg⟩
  obtain ⟨s, hs, _⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, Nat.find_min' ex ⟨q, hc, Or.inr hg⟩, hs.1, ?_, Nat.find_spec ex⟩
  intro a b hab hlt
  have hno := Nat.find_min ex hlt
  exact ⟨fun h => hno ⟨b, hab, Or.inl h⟩, le_of_not_gt fun h => hno ⟨b, hab, Or.inr h⟩⟩

theorem candidate_bound (k : ℕ) (hle : t ≤ p) : candidate k t ≤ (J (upper p)*8)*k := by
  have hd : dyadic k ∣ 8 := by unfold dyadic; split <;> decide
  have hj : J (upper t) ∣ J (upper p) := by
    apply Finset.lcm_dvd
    intro m hm
    have h := Finset.mem_Icc.mp hm
    exact small_dvd_J h.1 (h.2.trans (upper_monotone hle))
  have ha : Nat.lcm (J (upper t)) (dyadic k) ∣ J (upper p)*8 :=
    dvd_trans (Nat.lcm_dvd_mul _ _) (Nat.mul_dvd_mul hj hd)
  rw [mul_comm]
  by_cases hk : k = 0
  · simp [hk, candidate]
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero hk (mul_ne_zero (J_ne_zero _) (by decide))))
      (dvd_trans (Nat.lcm_dvd_mul _ _) (Nat.mul_dvd_mul_left k ha))

/-- A fixed constant bounds the ratio of the least witness to its quotient.
Using any witness below C k is equivalent to using the least such witness. -/
def BoundedRatios : Prop :=
  ∃ C : ℕ, ∀ k, (∃ n, Witness k n) → ∃ m, Witness k m ∧ m ≤ C*k

theorem bounded_of_failure (h : ¬Andrica) : BoundedRatios := by
  rw [andrica_iff_integer, IntegerAndrica] at h
  push Not at h
  obtain ⟨p, q, hc, hg⟩ := h
  refine ⟨J (upper p)*8, ?_⟩
  intro k hex
  obtain ⟨t, ht, hs⟩ := gap_stop k hc hg
  exact ⟨_, (candidate_iff hs).mp hex, candidate_bound k ht⟩

/-- The quotient of the initial lcm has no prime factors through p when
p ≥ 5. This allows the lower bound without analytic estimates on primes. -/
theorem initial_quotient (hp : 5 ≤ p) :
    ∃ k, Witness k (J (upper p)) ∧ ∀ r : ℕ, r.Prime → r ≤ p → ¬r ∣ k := by
  have hn := J_ne_zero (upper p)
  obtain ⟨g, h⟩ := hasDepth_exists hn
  obtain ⟨k, he⟩ := h.dvd hn
  have hc : ∀ r : ℕ, r ≤ p → Covers r (J (upper p)) :=
    fun _ hl _ hm => small_dvd_J hm.1 (hm.2.1.trans (upper_monotone hl))
  have h5 := Covers.five_iff.mp (hc 5 hp)
  have hg := (h.nontrivial_iff hn).mpr (by omega)
  exact ⟨k, ⟨hn, g, hg, he, h⟩, fun r hr hl =>
    h.retains hn he hr (hc r hl) (by intro; omega)⟩

theorem unbounded_of_andrica (ha : Andrica) : ¬BoundedRatios := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hl, hp⟩ := Nat.exists_infinite_primes (max (C+1) 5)
  obtain ⟨k, hw, hfree⟩ := initial_quotient (show 5 ≤ p by omega)
  obtain ⟨m, hm, hmk⟩ := hC k ⟨_, hw⟩
  have hd : p ∣ m := hm.prefix_from hp (fun r hr _ h => hfree r hr h)
    (fun r s hc _ => andrica_iff_integer.mp ha r s hc) hp.pos (by unfold upper; omega)
  obtain ⟨hn, g, hg, he, _⟩ := hm
  have hg' := (hp.dvd_mul.mp (he ▸ hd : p ∣ g*k)).resolve_right (hfree p hp le_rfl)
  have hpg := Nat.le_of_dvd (by omega : 0 < g) hg'
  have hk := right_ne_zero_of_mul (he ▸ hn : g*k ≠ 0)
  rw [he] at hmk
  have := Nat.le_of_mul_le_mul_right hmk (Nat.pos_of_ne_zero hk)
  omega

/-- A reformulation, with neither side asserted. -/
theorem andrica_failure_iff_bounded : ¬Andrica ↔ BoundedRatios :=
  ⟨bounded_of_failure, fun h ha => unbounded_of_andrica ha h⟩

theorem witness_one_iff (hn : n ≠ 0) : Witness 1 n ↔ 1 < n ∧ HasseClosed n := by
  constructor
  · rintro ⟨_, g, hg, he, h⟩
    rw [mul_one] at he
    subst g
    exact ⟨hg, fun _ hp hd => h.covers hp hd⟩
  · rintro ⟨hn1, hc⟩
    refine ⟨hn, n, hn1, (mul_one _).symm, hn, ?_⟩
    intro p hp
    by_cases hd : p ∣ n
    · exact (closed_depth hc hn hp hd).symm
    · have := depth_le p n
      rw [Nat.factorization_eq_zero_of_not_dvd hd] at *
      omega

theorem Witness.even (hw : Witness k n) (hk : 2 ∣ k) : ¬4 ∣ k ∧ 5 ∣ k := by
  obtain ⟨hv, hu⟩ := hw.two_rule.1 hk
  obtain ⟨hn, g, hg, he, h⟩ := hw
  have hk0 := right_ne_zero_of_mul (he ▸ hn : g*k ≠ 0)
  have h60 := h.sixty hg
  refine ⟨fun hd => ?_, ?_⟩
  · have := (four_dvd_iff hk0).mp hd
    omega
  · apply (Nat.prime_five.dvd_mul.mp (show 5 ∣ g*k by omega)).resolve_left
    intro h5
    have hd := Covers.five_iff.mp (h.covers Nat.prime_five h5)
    have := (eight_dvd_iff hn).mp (show 8 ∣ n by omega)
    omega

theorem Witness.stop (hw : Witness k n) : ∃ p, Stop k p := by
  by_cases h1 : k = 1
  · subst k
    have hfail := andrica_failure_iff_closed.mpr ⟨n, (witness_one_iff hw.1).mp hw⟩
    rw [andrica_iff_integer, IntegerAndrica] at hfail
    push Not at hfail
    obtain ⟨p, q, hc, hg⟩ := hfail
    obtain ⟨r, _, hs⟩ := gap_stop 1 hc hg
    exact ⟨r, hs⟩
  by_cases h2 : 2 ∣ k
  · exact stop_exists Nat.prime_five (by decide) (hw.even h2).2
  have hk1 : 1 < k := by omega
  obtain ⟨q, hq, hd, _⟩ := largestPrime_exists hk1
  have hq2 := hq.two_le
  have hne : q ≠ 2 := fun he => h2 (he ▸ hd)
  exact stop_exists hq (by omega) hd

/-- Every realized quotient, including 1, has an explicit least index
which divides every other witness. -/
theorem least_witness (hex : ∃ n, Witness k n) :
    ∃ p, Stop k p ∧ IsLeast {n | Witness k n} (candidate k p) ∧
      ∀ n, Witness k n → candidate k p ∣ n := by
  obtain ⟨n, hw⟩ := hex
  obtain ⟨p, hs⟩ := hw.stop
  exact ⟨p, hs, least_candidate hs ⟨n, hw⟩, fun _ h => h.forces_candidate hs⟩

/-- A witness for the unit quotient gives a witness for every larger prime.
The obstruction to q contributing at n*q is just q+1. -/
theorem Witness.large_prime (hw : Witness 1 n) (hq : q.Prime) (hlt : n < q) :
    Witness q (n*q) := by
  classical
  obtain ⟨hn1, hc⟩ := (witness_one_iff hw.1).mp hw
  have hn := hw.1
  have hq0 := hq.ne_zero
  have h8 := eight_dvd_of_closed hc hn1
  have hnew := mul_ne_zero hn hq0
  refine ⟨hnew, n, hn1, rfl, hn, ?_⟩
  intro p hp
  by_cases hd : p ∣ n
  · have hnq : ¬p ∣ q := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
      omega
    have hcn : Covers p (n*q) := fun m hm => dvd_trans (hc p hp hd m hm) (dvd_mul_right n q)
    have hx : ¬(p = 2 ∧ (n*q).factorization 2 = 2) := by
      have := (eight_dvd_iff hnew).mp (dvd_trans h8 (dvd_mul_right n q))
      omega
    rw [depth, ite_eq_left hcn, ite_eq_right hx, Nat.factorization_mul hn hq0,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnq, add_zero]
  · have hno : ¬Covers p (n*q) := by
      intro hcp
      have hpd := (hp.dvd_mul.mp (covers_prime hp hcp)).resolve_left hd
      have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpd
      subst p
      have hs := hcp (q+1) (by unfold HasseOrder upper; omega)
      have hcop : q.Coprime (q+1) := Nat.coprime_self_add_right.mpr (by simp)
      have hdn : q+1 ∣ n := hcop.symm.dvd_of_dvd_mul_right hs
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hd, depth, ite_eq_right hno]

theorem cofinite_prime_quotients_of_failure (h : ¬Andrica) :
    ∃ n, Witness 1 n ∧ ∀ q : ℕ, q.Prime → n < q → Witness q (n*q) := by
  obtain ⟨n, hn, hc⟩ := andrica_failure_iff_closed.mp h
  have hw := (witness_one_iff (by omega : n ≠ 0)).mpr ⟨hn, hc⟩
  exact ⟨n, hw, fun _ hq hlt => hw.large_prime hq hlt⟩

end EDSBridge
