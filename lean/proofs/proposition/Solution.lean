import Target

private lemma prod_le_prod_of_nonneg {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hft
    exact mul_le_mul hga (ih hft hfgt) hprod_nn (le_trans hfa hga)

private lemma exists_primes_ge_41_prod_small :
    ∃ Q : Finset ℕ, (∀ q ∈ Q, Nat.Prime q ∧ 41 ≤ q) ∧
      ∏ q ∈ Q, (1 - (1 : ℝ) / (q : ℝ)) ≤ 1 / 10 := by
  have hns : ¬ Summable (fun p : Nat.Primes => (1 : ℝ) / ((p : ℕ) : ℝ)) :=
    Nat.Primes.not_summable_one_div
  have hnonneg : ∀ p : Nat.Primes, (0 : ℝ) ≤ 1 / ((p : ℕ) : ℝ) := fun p => by positivity
  have hunb : ∃ S : Finset Nat.Primes, (51 : ℝ) < ∑ p ∈ S, (1 : ℝ) / ((p : ℕ) : ℝ) := by
    by_contra h
    push Not at h
    exact hns (summable_of_sum_le hnonneg h)
  obtain ⟨S, hS⟩ := hunb
  let S_lt := S.filter (fun p : Nat.Primes => (p : ℕ) < 41)
  let S_ge := S.filter (fun p : Nat.Primes => ¬ ((p : ℕ) < 41))
  have hsplit : ∑ p ∈ S, (1 : ℝ) / ((p : ℕ) : ℝ) =
      (∑ p ∈ S_lt, (1 : ℝ) / ((p : ℕ) : ℝ)) + (∑ p ∈ S_ge, (1 : ℝ) / ((p : ℕ) : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p : Nat.Primes => (p : ℕ) < 41)]
  have hlt_card : S_lt.card ≤ 41 := by
    have hsub : S_lt.image (fun p : Nat.Primes => (p : ℕ)) ⊆ Finset.range 41 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hinj : Set.InjOn (fun p : Nat.Primes => (p : ℕ)) (S_lt : Set Nat.Primes) :=
      fun _ _ _ _ h => Subtype.ext h
    calc S_lt.card = (S_lt.image (fun p : Nat.Primes => (p : ℕ))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range 41).card := Finset.card_le_card hsub
      _ = 41 := Finset.card_range 41
  have hlt_sum : ∑ p ∈ S_lt, (1 : ℝ) / ((p : ℕ) : ℝ) ≤ 41 := by
    calc ∑ p ∈ S_lt, (1 : ℝ) / ((p : ℕ) : ℝ)
        ≤ ∑ _p ∈ S_lt, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro p _
          have hp : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_le
          exact div_le_one_of_le₀ hp (by positivity)
      _ = (S_lt.card : ℝ) := by simp
      _ ≤ 41 := by exact_mod_cast hlt_card
  have hge_sum : (10 : ℝ) < ∑ p ∈ S_ge, (1 : ℝ) / ((p : ℕ) : ℝ) := by linarith
  let Q : Finset ℕ := S_ge.image (fun p : Nat.Primes => (p : ℕ))
  refine ⟨Q, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hge41 : 41 ≤ (p : ℕ) := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    exact ⟨p.prop, hge41⟩
  · have hinj : Set.InjOn (fun p : Nat.Primes => (p : ℕ)) (S_ge : Set Nat.Primes) :=
      fun _ _ _ _ h => Subtype.ext h
    have hQsum : ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) = ∑ p ∈ S_ge, (1 : ℝ) / ((p : ℕ) : ℝ) :=
      Finset.sum_image (fun _ ha _ hb h => hinj ha hb h)
    have hQsum10 : (10 : ℝ) < ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) := hQsum ▸ hge_sum
    have hprod_le : ∏ q ∈ Q, (1 - (1 : ℝ) / (q : ℝ)) ≤ ∏ q ∈ Q, Real.exp (-(1 : ℝ) / (q : ℝ)) := by
      apply prod_le_prod_of_nonneg
      · intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_le
        have hdiv : (1 : ℝ) / ((p : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
        linarith
      · intro q _
        have h := Real.add_one_le_exp (-(1 : ℝ) / (q : ℝ))
        have heq : -(1 : ℝ) / (q : ℝ) + 1 = 1 - 1 / (q : ℝ) := by ring
        linarith
    have hprod_exp : ∏ q ∈ Q, Real.exp (-(1 : ℝ) / (q : ℝ)) = Real.exp (-(∑ q ∈ Q, (1 : ℝ) / (q : ℝ))) := by
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro q _
      ring
    have hexp_le : Real.exp (-(∑ q ∈ Q, (1 : ℝ) / (q : ℝ))) ≤ Real.exp (-10) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp10 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    have hexp_neg10 : Real.exp (-10) ≤ 1 / 10 := by
      rw [Real.exp_neg]
      have h1 : (Real.exp 10)⁻¹ ≤ (11 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp10
      linarith
    linarith

private lemma sum_Ico_inv_sq_le (N : ℕ) :
    ∑ m ∈ Finset.Ico 41 N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / 40 := by
  induction N with
  | zero => simp
  | succ k ih =>
    by_cases hk : 41 ≤ k
    · have hle : ∀ m ∈ Finset.Ico 41 (k + 1),
          (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
        intro m hm
        have hm41 : (41 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
        have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
        have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
        rw [div_sub_div _ _ hm1.ne' hm0.ne']
        have hnum : (1 : ℝ) * (m : ℝ) - ((m : ℝ) - 1) * 1 = 1 := by ring
        rw [hnum]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have htel : ∀ n : ℕ, 41 ≤ n →
          ∑ m ∈ Finset.Ico 41 n, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) = 1 / 40 - 1 / ((n : ℝ) - 1) := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ihr =>
          by_cases hr : 41 ≤ r
          · rw [Finset.sum_Ico_succ_top hr, ihr hr]
            push_cast
            ring
          · have hr40 : r = 40 := by omega
            subst hr40
            simp
            norm_num
      calc ∑ m ∈ Finset.Ico 41 (k + 1), (1 : ℝ) / ((m : ℝ) ^ 2)
          ≤ ∑ m ∈ Finset.Ico 41 (k + 1), (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) :=
            Finset.sum_le_sum hle
        _ = 1 / 40 - 1 / (((k + 1 : ℕ) : ℝ) - 1) := htel (k + 1) (by omega)
        _ ≤ 1 / 40 := by
            have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) - 1 := by
              have : (41 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              push_cast
              linarith
            have : (0 : ℝ) ≤ 1 / (((k + 1 : ℕ) : ℝ) - 1) := by positivity
            linarith
    · have hemp : Finset.Ico 41 (k + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hemp]
      norm_num

private lemma sum_inv_sq_le_of_ge_41 (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 41 ≤ q) :
    ∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / 40 := by
  let N := Q.sup id + 1
  have hsub : Q ⊆ Finset.Ico 41 N := by
    intro q hq
    refine Finset.mem_Ico.mpr ⟨hQ q hq, ?_⟩
    have hle : q ≤ Q.sup id := Finset.le_sup (f := id) hq
    omega
  calc ∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) ^ 2)
      ≤ ∑ m ∈ Finset.Ico 41 N, (1 : ℝ) / ((m : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / 40 := sum_Ico_inv_sq_le N

private lemma totient_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, p).totient = ∏ p ∈ P, (p - 1) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haP : Nat.Prime a := hP a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, Nat.Prime p := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpP : Nat.Prime p := hsP p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes haP hpP).mpr hne
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime haP, ih hsP]

private lemma prod_dvd_of_all_primes_dvd (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (r : ℕ) (hr : ∀ p ∈ P, p ∣ r) : (∏ p ∈ P, p) ∣ r := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haP : Nat.Prime a := hP a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, Nat.Prime p := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpP : Nat.Prime p := hsP p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes haP hpP).mpr hne
    rw [Finset.prod_insert ha]
    exact hcop.mul_dvd_of_dvd_of_dvd (hr a (Finset.mem_insert_self a s))
      (ih hsP (fun p hp => hr p (Finset.mem_insert_of_mem hp)))

private lemma prime_dvd_prod_iff (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {p : ℕ} (hp : Nat.Prime p) : p ∣ (∏ q ∈ P, q) ↔ p ∈ P := by
  constructor
  · intro hdvd
    rw [hp.prime.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨q, hq, hpq⟩
    have hqP : Nat.Prime q := hP q hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqP).mp hpq
    exact heq ▸ hq
  · intro hpP
    exact Finset.dvd_prod_of_mem _ hpP


private lemma final_arith {n a1 a2 a3 : ℝ}
    (hn : 1000 ≤ n)
    (ha1 : (19 / 20 : ℝ) * n - 1 ≤ a1)
    (ha2_nn : 0 ≤ a2)
    (ha2 : a2 ≤ (11 / 80 : ℝ) * n ^ 2)
    (ha3 : (n / 2 - 1) * (n / 2 - 2) * (n / 2 - 3) / 6 ≤ a3) :
    a2 * a2 < a1 * a3 := by
  have h1 : (949 / 1000 : ℝ) * n ≤ a1 := by linarith
  have h3a : (499 / 1000 : ℝ) * n ≤ n / 2 - 1 := by linarith
  have h3b : (498 / 1000 : ℝ) * n ≤ n / 2 - 2 := by linarith
  have h3c : (497 / 1000 : ℝ) * n ≤ n / 2 - 3 := by linarith
  have hm12 : ((499 / 1000 : ℝ) * n) * ((498 / 1000 : ℝ) * n) ≤ (n / 2 - 1) * (n / 2 - 2) :=
    mul_le_mul h3a h3b (by linarith) (by linarith)
  have hm123 : ((499 / 1000 : ℝ) * n) * ((498 / 1000 : ℝ) * n) * ((497 / 1000 : ℝ) * n) ≤
      (n / 2 - 1) * (n / 2 - 2) * (n / 2 - 3) :=
    mul_le_mul hm12 h3c (by linarith) (by nlinarith)
  have h3 : (499 * 498 * 497 / (6 * 1000 ^ 3 : ℝ)) * n ^ 3 ≤ a3 := by
    have heq : ((499 / 1000 : ℝ) * n) * ((498 / 1000 : ℝ) * n) * ((497 / 1000 : ℝ) * n) / 6 =
        (499 * 498 * 497 / (6 * 1000 ^ 3 : ℝ)) * n ^ 3 := by ring
    linarith
  have hprod : ((949 / 1000 : ℝ) * n) * ((499 * 498 * 497 / (6 * 1000 ^ 3 : ℝ)) * n ^ 3) ≤ a1 * a3 :=
    mul_le_mul h1 h3 (by positivity) (by linarith)
  have hsq : a2 * a2 ≤ ((11 / 80 : ℝ) * n ^ 2) * ((11 / 80 : ℝ) * n ^ 2) :=
    mul_le_mul ha2 ha2 ha2_nn (by positivity)
  have hsq' : a2 * a2 ≤ (121 / 6400 : ℝ) * n ^ 4 := by
    have heq : ((11 / 80 : ℝ) * n ^ 2) * ((11 / 80 : ℝ) * n ^ 2) = (121 / 6400 : ℝ) * n ^ 4 := by ring
    linarith
  have hprod' : ((949 / 1000 : ℝ) * (499 * 498 * 497 / (6 * 1000 ^ 3 : ℝ))) * n ^ 4 ≤ a1 * a3 := by
    have heq : ((949 / 1000 : ℝ) * n) * ((499 * 498 * 497 / (6 * 1000 ^ 3 : ℝ)) * n ^ 3) =
        ((949 / 1000 : ℝ) * (499 * 498 * 497 / (6 * 1000 ^ 3 : ℝ))) * n ^ 4 := by ring
    linarith
  have hconst : (121 / 6400 : ℝ) < (949 / 1000 : ℝ) * (499 * 498 * 497 / (6 * 1000 ^ 3 : ℝ)) := by norm_num
  have hn4 : (0 : ℝ) < n ^ 4 := by positivity
  have hmid := mul_lt_mul_of_pos_right hconst hn4
  linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro htarget
  obtain ⟨Q, hQ, hQprod⟩ := exists_primes_ge_41_prod_small
  have h2notQ : 2 ∉ Q := by
    intro h2
    have := (hQ 2 h2).2
    omega
  let P : Finset ℕ := insert 2 Q
  have hP : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hq
    · exact Nat.prime_two
    · exact (hQ p hq).1
  let n : ℕ := ∏ p ∈ P, p
  have hn_eq : n = 2 * ∏ q ∈ Q, q := Finset.prod_insert h2notQ
  have hQcard2 : 2 ≤ Q.card := by
    by_contra hlt
    push Not at hlt
    have h1 : Q.card = 0 ∨ Q.card = 1 := by omega
    rcases h1 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0] at hQprod
      norm_num at hQprod
    · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h1
      have hq41 : (41 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hQ q (Finset.mem_singleton_self q)).2
      simp only [Finset.prod_singleton] at hQprod
      have hdiv : (1 : ℝ) / (q : ℝ) ≤ 1 / 41 := one_div_le_one_div_of_le (by norm_num) hq41
      linarith
  have hn_ge : 1000 ≤ n := by
    have hprod_ge : 41 ^ Q.card ≤ ∏ q ∈ Q, q := by
      calc 41 ^ Q.card = ∏ _q ∈ Q, (41 : ℕ) := by simp
        _ ≤ ∏ q ∈ Q, q := Finset.prod_le_prod (fun q hq => (hQ q hq).2)
    have hpow : 41 ^ 2 ≤ 41 ^ Q.card := Nat.pow_le_pow_right (by norm_num) hQcard2
    omega
  have hn2 : 2 ≤ n := by omega
  have hspec := htarget n hn2 1
  dsimp only at hspec
  let isVertex : Fin n → Prop := fun r =>
    (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p ∣ r.val) ∧
    (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ ¬ (p ∣ r.val))
  let a : ℕ → ℕ := fun j =>
    (((Finset.univ : Finset (Fin n)).powersetCard j).filter fun S =>
      (∀ r ∈ S, isVertex r) ∧
      (∀ r ∈ S, ∀ s ∈ S, r ≠ s →
        ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p ∣ r.val ∧ p ∣ s.val)).card
  have hspec' : a 1 * a 3 ≤ a 2 * a 2 := hspec
  have hV_of_ne_zero : ∀ r : Fin n, r.val ≠ 0 → ¬ Nat.Coprime r.val n → isVertex r := by
    intro r hr0 hncop
    constructor
    · have hgcd : Nat.gcd r.val n ≠ 1 := hncop
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgcd
      exact ⟨p, hp, dvd_trans hpd (Nat.gcd_dvd_right _ _), dvd_trans hpd (Nat.gcd_dvd_left _ _)⟩
    · by_contra hall
      push Not at hall
      have hndvd : n ∣ r.val := prod_dvd_of_all_primes_dvd P hP r.val (fun p hp =>
        hall p (hP p hp) ((prime_dvd_prod_iff P hP (hP p hp)).mpr hp))
      have hrle : n ≤ r.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hndvd
      omega
  have ha1_lb : n - n.totient - 1 ≤ a 1 := by
    let G : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => r.val ≠ 0 ∧ ¬ Nat.Coprime r.val n)
    have hG_le_a1 : G.card ≤ a 1 := by
      have hsub : G.image (fun r => ({r} : Finset (Fin n))) ⊆
          ((Finset.univ : Finset (Fin n)).powersetCard 1).filter (fun S =>
            (∀ r ∈ S, isVertex r) ∧
            (∀ r ∈ S, ∀ s ∈ S, r ≠ s →
              ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p ∣ r.val ∧ p ∣ s.val)) := by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨r, hr, rfl⟩
        have hrG := (Finset.mem_filter.mp hr).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton r⟩, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_singleton.mp hx]
          exact hV_of_ne_zero r hrG.1 hrG.2
        · intro x hx y hy hxy
          rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
          exact absurd rfl hxy
      have hinj : Set.InjOn (fun r : Fin n => ({r} : Finset (Fin n))) (G : Set (Fin n)) :=
        fun _ _ _ _ h => Finset.singleton_injective h
      calc G.card = (G.image (fun r => ({r} : Finset (Fin n)))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ a 1 := Finset.card_le_card hsub
    have hcomp : G.card + (Finset.univ.filter (fun r : Fin n => r.val = 0 ∨ Nat.Coprime r.val n)).card = n := by
      let B : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => r.val = 0 ∨ Nat.Coprime r.val n)
      have hdisj : Disjoint G B := by
        rw [Finset.disjoint_left]
        intro r hrG hrB
        have h1 := (Finset.mem_filter.mp hrG).2
        have h2 := (Finset.mem_filter.mp hrB).2
        rcases h2 with h0 | hc
        · exact h1.1 h0
        · exact h1.2 hc
      have hunion : G ∪ B = Finset.univ := by
        ext r
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, G, B]
        by_cases h0 : r.val = 0
        · exact Or.inr (Or.inl h0)
        · by_cases hc : Nat.Coprime r.val n
          · exact Or.inr (Or.inr hc)
          · exact Or.inl ⟨h0, hc⟩
      calc G.card + B.card = (G ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
        _ = (Finset.univ : Finset (Fin n)).card := by rw [hunion]
        _ = n := by simp
    have hbad_le : (Finset.univ.filter (fun r : Fin n => r.val = 0 ∨ Nat.Coprime r.val n)).card ≤ 1 + n.totient := by
      let Z : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => r.val = 0)
      let C : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => Nat.Coprime r.val n)
      have hsub : Finset.univ.filter (fun r : Fin n => r.val = 0 ∨ Nat.Coprime r.val n) ⊆ Z ∪ C := by
        intro r hr
        rcases (Finset.mem_filter.mp hr).2 with h0 | hc
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      have hZ : Z.card ≤ 1 := by
        have hZsub : Z ⊆ {⟨0, by omega⟩} := by
          intro r hr
          exact Finset.mem_singleton.mpr (Fin.ext (Finset.mem_filter.mp hr).2)
        exact (Finset.card_le_card hZsub).trans (by simp)
      have hC : C.card = n.totient := by
        rw [Nat.totient]
        have himg : C.image Fin.val = (Finset.range n).filter (fun k => n.Coprime k) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, C]
          constructor
          · rintro ⟨r, hr, rfl⟩
            exact ⟨r.isLt, hr.symm⟩
          · rintro ⟨hk, hc⟩
            exact ⟨⟨k, hk⟩, hc.symm, rfl⟩
        have hinj : Set.InjOn Fin.val (C : Set (Fin n)) := fun _ _ _ _ h => Fin.ext h
        rw [← Finset.card_image_of_injOn hinj, himg]
      calc (Finset.univ.filter (fun r : Fin n => r.val = 0 ∨ Nat.Coprime r.val n)).card
          ≤ (Z ∪ C).card := Finset.card_le_card hsub
        _ ≤ Z.card + C.card := Finset.card_union_le Z C
        _ ≤ 1 + n.totient := by omega
    omega
  have htot_real : (n.totient : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
    have htot_eq : n.totient = ∏ p ∈ P, (p - 1) := totient_prod_primes P hP
    have htot_eq2 : n.totient = ∏ q ∈ Q, (q - 1) := by
      rw [htot_eq, Finset.prod_insert h2notQ]
      simp
    have hcast_tot : (n.totient : ℝ) = ∏ q ∈ Q, ((q : ℝ) - 1) := by
      rw [htot_eq2, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro q hq
      have hq1 : 1 ≤ q := (hQ q hq).1.one_le
      rw [Nat.cast_sub hq1, Nat.cast_one]
    have hcast_n : (n : ℝ) = 2 * ∏ q ∈ Q, (q : ℝ) := by
      rw [hn_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod]
    have hprod_pos : (0 : ℝ) < ∏ q ∈ Q, (q : ℝ) := by
      apply Finset.prod_pos
      intro q hq
      have : 0 < q := (hQ q hq).1.pos
      positivity
    have hratio : (∏ q ∈ Q, ((q : ℝ) - 1)) = (∏ q ∈ Q, (q : ℝ)) * (∏ q ∈ Q, (1 - (1 : ℝ) / (q : ℝ))) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro q hq
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (hQ q hq).1.ne_zero
      field_simp
    rw [hcast_tot, hcast_n, hratio]
    nlinarith
  have ha1_real : (19 / 20 : ℝ) * (n : ℝ) - 1 ≤ (a 1 : ℝ) := by
    have h1 : (n : ℝ) - (n.totient : ℝ) - 1 ≤ (a 1 : ℝ) := by
      have hle : n ≤ a 1 + n.totient + 1 := by omega
      have hleR : (n : ℝ) ≤ (a 1 : ℝ) + (n.totient : ℝ) + 1 := by exact_mod_cast hle
      linarith
    linarith
  have ha3_lb : Nat.choose (n / 2 - 1) 3 ≤ a 3 := by
    let E : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => r.val ≠ 0 ∧ 2 ∣ r.val)
    have hE_card : n / 2 - 1 ≤ E.card := by
      let f : Fin (n / 2 - 1) → Fin n := fun k => ⟨2 * (k.val + 1), by omega⟩
      have hf_mem : ∀ k : Fin (n / 2 - 1), f k ∈ E := by
        intro k
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp [f]; omega
        · exact ⟨k.val + 1, rfl⟩
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have hval : 2 * (x.val + 1) = 2 * (y.val + 1) := congrArg Fin.val hxy
        exact Fin.ext (by omega)
      have hsub : Finset.univ.image f ⊆ E := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact hf_mem k
      calc n / 2 - 1 = (Finset.univ : Finset (Fin (n / 2 - 1))).card := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ E.card := Finset.card_le_card hsub
    have hsub3 : E.powersetCard 3 ⊆
        ((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun S =>
          (∀ r ∈ S, isVertex r) ∧
          (∀ r ∈ S, ∀ s ∈ S, r ≠ s →
            ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p ∣ r.val ∧ p ∣ s.val)) := by
      intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hSE, hScard⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ?_, ?_⟩
      · intro r hr
        have hrE := (Finset.mem_filter.mp (hSE hr)).2
        have hncop : ¬ Nat.Coprime r.val n := by
          intro hc
          have h2dvd : 2 ∣ Nat.gcd r.val n := Nat.dvd_gcd hrE.2 ⟨∏ q ∈ Q, q, hn_eq⟩
          rw [hc.gcd_eq_one] at h2dvd
          omega
        exact hV_of_ne_zero r hrE.1 hncop
      · intro r hr s hs _
        have hrE := (Finset.mem_filter.mp (hSE hr)).2
        have hsE := (Finset.mem_filter.mp (hSE hs)).2
        exact ⟨2, Nat.prime_two, ⟨∏ q ∈ Q, q, hn_eq⟩, hrE.2, hsE.2⟩
    calc Nat.choose (n / 2 - 1) 3 ≤ Nat.choose E.card 3 := Nat.choose_le_choose 3 hE_card
      _ = (E.powersetCard 3).card := (Finset.card_powersetCard 3 E).symm
      _ ≤ a 3 := Finset.card_le_card hsub3
  have ha3_real : ((n : ℝ) / 2 - 1) * ((n : ℝ) / 2 - 2) * ((n : ℝ) / 2 - 3) / 6 ≤ (a 3 : ℝ) := by
    have h6 : (n / 2 - 1) * (n / 2 - 2) * (n / 2 - 3) = 6 * Nat.choose (n / 2 - 1) 3 := by
      have hm : 3 ≤ n / 2 - 1 := by omega
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (n / 2 - 1) 3
      have hdesc_eq : (n / 2 - 1).descFactorial 3 = (n / 2 - 1) * (n / 2 - 2) * (n / 2 - 3) := by
        simp [Nat.descFactorial_succ, Nat.sub_sub, mul_comm]
      rw [← hdesc_eq, hdesc]
      norm_num
    have h6le : (n / 2 - 1) * (n / 2 - 2) * (n / 2 - 3) ≤ 6 * a 3 := by omega
    have h6R : ((n / 2 - 1 : ℕ) : ℝ) * ((n / 2 - 2 : ℕ) : ℝ) * ((n / 2 - 3 : ℕ) : ℝ) ≤ 6 * (a 3 : ℝ) := by
      exact_mod_cast h6le
    have hn2_even : 2 * (n / 2) = n := by omega
    have hdiv2 : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
      have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn2_even
      linarith
    have hc1 : ((n / 2 - 1 : ℕ) : ℝ) = (n : ℝ) / 2 - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one, hdiv2]
    have hc2 : ((n / 2 - 2 : ℕ) : ℝ) = (n : ℝ) / 2 - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat, hdiv2]
    have hc3 : ((n / 2 - 3 : ℕ) : ℝ) = (n : ℝ) / 2 - 3 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat, hdiv2]
    rw [hc1, hc2, hc3] at h6R
    linarith
  have ha2_real : (a 2 : ℝ) ≤ (11 / 80 : ℝ) * (n : ℝ) ^ 2 := by
    let M : ℕ → Finset (Fin n) := fun p => Finset.univ.filter (fun r : Fin n => p ∣ r.val)
    have hsub2 : ((Finset.univ : Finset (Fin n)).powersetCard 2).filter (fun S =>
          (∀ r ∈ S, isVertex r) ∧
          (∀ r ∈ S, ∀ s ∈ S, r ≠ s →
            ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p ∣ r.val ∧ p ∣ s.val)) ⊆
        P.biUnion (fun p => (M p).powersetCard 2) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, _, hSadj⟩
      rcases Finset.mem_powersetCard.mp hSp with ⟨_, hScard⟩
      obtain ⟨r, s, hrs, rfl⟩ := Finset.card_eq_two.mp hScard
      obtain ⟨p, hp, hpn, hpr, hps⟩ := hSadj r (by simp) s (by simp) hrs
      refine Finset.mem_biUnion.mpr ⟨p, (prime_dvd_prod_iff P hP hp).mp hpn, ?_⟩
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hrs⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hps⟩
    have ha2_le : a 2 ≤ ∑ p ∈ P, Nat.choose (M p).card 2 := by
      calc a 2 ≤ (P.biUnion (fun p => (M p).powersetCard 2)).card := Finset.card_le_card hsub2
        _ ≤ ∑ p ∈ P, ((M p).powersetCard 2).card := Finset.card_biUnion_le
        _ = ∑ p ∈ P, Nat.choose (M p).card 2 := by simp [Finset.card_powersetCard]
    have hMp_card : ∀ p ∈ P, (M p).card ≤ n / p := by
      intro p hp
      have hp_pos : 0 < p := (hP p hp).pos
      have hpdvd : p ∣ n := Finset.dvd_prod_of_mem _ hp
      let g : Fin n → ℕ := fun r => r.val / p
      have hgsub : (M p).image g ⊆ Finset.range (n / p) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
        refine Finset.mem_range.mpr ?_
        have hrlt : r.val < n := r.isLt
        rcases hpdvd with ⟨k, hk⟩
        have hnk : n / p = k := by rw [hk, Nat.mul_div_cancel_left k hp_pos]
        rw [hnk]
        exact (Nat.div_lt_iff_lt_mul hp_pos).mpr (by rw [mul_comm, ← hk]; exact hrlt)
      have hginj : Set.InjOn g (M p : Set (Fin n)) := by
        intro r hr s hs hEq
        have hpr : p ∣ r.val := (Finset.mem_filter.mp hr).2
        have hps : p ∣ s.val := (Finset.mem_filter.mp hs).2
        have hdiv_eq : r.val / p = s.val / p := hEq
        apply Fin.ext
        calc r.val = p * (r.val / p) := (Nat.mul_div_cancel' hpr).symm
          _ = p * (s.val / p) := by rw [hdiv_eq]
          _ = s.val := Nat.mul_div_cancel' hps
      calc (M p).card = ((M p).image g).card := (Finset.card_image_of_injOn hginj).symm
        _ ≤ (Finset.range (n / p)).card := Finset.card_le_card hgsub
        _ = n / p := Finset.card_range _
    have ha2_R : (a 2 : ℝ) ≤ ∑ p ∈ P, ((n : ℝ) ^ 2 / 2) * (1 / ((p : ℝ) ^ 2)) := by
      calc (a 2 : ℝ) ≤ ((∑ p ∈ P, Nat.choose (M p).card 2 : ℕ) : ℝ) := by exact_mod_cast ha2_le
        _ = ∑ p ∈ P, (Nat.choose (M p).card 2 : ℝ) := by rw [Nat.cast_sum]
        _ ≤ ∑ p ∈ P, ((n : ℝ) ^ 2 / 2) * (1 / ((p : ℝ) ^ 2)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hc2 : 2 * Nat.choose (M p).card 2 ≤ (M p).card * (M p).card := by
            rw [Nat.choose_two_right]
            have h1 : 2 * ((M p).card * ((M p).card - 1) / 2) ≤ (M p).card * ((M p).card - 1) :=
              Nat.mul_div_le _ 2
            have h2 : (M p).card * ((M p).card - 1) ≤ (M p).card * (M p).card :=
              Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            omega
          have hle_div : (M p).card ≤ n / p := hMp_card p hp
          have hmul_le : p * (M p).card ≤ n := by
            calc p * (M p).card ≤ p * (n / p) := Nat.mul_le_mul_left p hle_div
              _ ≤ n := Nat.mul_div_le n p
          have hmul_R : (p : ℝ) * ((M p).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul_le
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hP p hp).pos
          have hcard_R : ((M p).card : ℝ) ≤ (n : ℝ) / (p : ℝ) := (le_div_iff₀' hp_pos).mpr hmul_R
          have hc2_R : 2 * (Nat.choose (M p).card 2 : ℝ) ≤ ((M p).card : ℝ) ^ 2 := by
            have : (2 * Nat.choose (M p).card 2 : ℝ) ≤ ((M p).card : ℝ) * ((M p).card : ℝ) := by
              exact_mod_cast hc2
            linarith [sq ((M p).card : ℝ)]
          have hsq : ((M p).card : ℝ) ^ 2 ≤ ((n : ℝ) / (p : ℝ)) ^ 2 := by
            nlinarith [hcard_R, (Nat.cast_nonneg (M p).card : (0 : ℝ) ≤ ((M p).card : ℝ))]
          have hrew : ((n : ℝ) / (p : ℝ)) ^ 2 / 2 = ((n : ℝ) ^ 2 / 2) * (1 / ((p : ℝ) ^ 2)) := by
            field_simp
          linarith
    have hsum_P : ∑ p ∈ P, ((n : ℝ) ^ 2 / 2) * (1 / ((p : ℝ) ^ 2)) =
        ((n : ℝ) ^ 2 / 2) * (1 / 4 + ∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) ^ 2)) := by
      rw [← Finset.mul_sum, Finset.sum_insert h2notQ]
      norm_num
    have hsum_Q : ∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / 40 :=
      sum_inv_sq_le_of_ge_41 Q (fun q hq => (hQ q hq).2)
    rw [hsum_P] at ha2_R
    have hn2_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    nlinarith
  have hn_R : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hstrict : (a 2 : ℝ) * (a 2 : ℝ) < (a 1 : ℝ) * (a 3 : ℝ) :=
    final_arith hn_R ha1_real (Nat.cast_nonneg _) ha2_real ha3_real
  have hspec_R : (a 1 : ℝ) * (a 3 : ℝ) ≤ (a 2 : ℝ) * (a 2 : ℝ) := by exact_mod_cast hspec'
  linarith
