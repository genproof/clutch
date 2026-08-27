From clutch.tachis Require Import adequacy.
From clutch.tachis Require Import ert_weakestpre problang_wp.
From clutch.common Require Import ectx_language.
From clutch.prob_lang Require Import notation tactics metatheory.
From clutch.prob_lang Require Export lang.
From clutch.tachis Require Export expected_time_credits ert_weakestpre problang_wp proofmode
  derived_laws cost_models ert_rules.
From iris.proofmode Require Export proofmode.
From Coquelicot Require Import Rcomplements Rbar Lim_seq.
From clutch.pure_complete Require Import pure term prob_additional.
Set Default Proof Using "Type*".
#[local] Open Scope R.

(* Some misc lemmas *)

Lemma is_finite_dec x:
  {is_finite x} + {¬ is_finite x}.
Proof.
  rewrite /is_finite.
  destruct x; simpl.
  - by left.
  - right. unfold not. intros. inversion H.
  - right. unfold not. intros. inversion H.
Qed.

Lemma reducible_dec {δ} (x : mstate δ):
  {reducible x} + {¬ reducible x}.
Proof.
  destruct (Rle_dec (SeriesC (step x)) 0).
  - right. 
    apply not_reducible. rewrite /irreducible.
    intros. replace (step x) with (dzero : distr (mstate δ)); auto.
    symmetry. apply SeriesC_zero_dzero.
    apply Rle_antisym; auto. 
  - left. 
    apply mass_pos_reducible. lra.
Qed.

Lemma finite_bounded n (f : fin n -> R):
  (∀ x, 0 <= f x) ->
  ∃ r, 0 <= r ∧ ∀ x, f x <= r.
Proof.
  induction n.
  { 
    intros. exists 0. 
    split; try lra.
    intros. 
    apply Fin.case0. apply x.
  }
  intros.
  epose proof (IHn (f ∘ Fin.FS) _) as [r [Hp Hr]].
  assert (n < S n)%nat; try lia.
  destruct (Rle_dec (f 0%fin) r).
  {
    exists r.
    split; auto.
    by apply (fin_S_inv (n := n)).
  }
  exists (f 0%fin).
  split; auto.
  apply (fin_S_inv (n := n)); try lra. 
  intros.
  etrans.
  { apply Hr. }
  lra.
  Unshelve.
  by simpl.
Qed.

Lemma list_bounded {A} (L : list A) (g : A -> R):
  ∃ r, 0 <= r ∧ ∀ x, x ∈ L -> g x <= r.
Proof.
  induction L as [|a L [r [Hr0 Hr]]].
  - exists 0. split; [lra|]. intros x Hx. by apply elem_of_nil in Hx.
  - exists (Rmax (g a) r). split.
    + etrans; [apply Hr0 | apply Rmax_r].
    + intros x Hx. apply elem_of_cons in Hx as [->|Hx].
      * apply Rmax_l.
      * etrans; [by apply Hr | apply Rmax_r].
Qed.

Lemma prim_step_fin e σ:
  reducible (e, σ) ->
  (∃ ρ, prim_step e σ = dret ρ) 
  ∨ (∃ n (g : (fin n) -> cfg), 
    prim_step e σ = dmap g (dunif n) ∧ (Inj eq eq g))
  ∨ (∃ (num den loc : Z) (εpos : (0 < IZR num / IZR den)) l,
       prim_step e σ = dmap (fill_lift l ∘ λ z : Z, (Val #z, σ)) (laplace_rat num den loc)).
Proof.
  rewrite /reducible.
  simpl.
  rewrite /prim_step.
  intros.
  destruct H as [[e' σ'] ].
  simpl in *.
  assert (∀ n, Inj eq eq (λ n0 : fin (S (Z.to_nat n)), (#n0, σ))). {
    intros.
    unfold Inj.
    intros.
    inversion H0. 
    by apply Nat2Z.inj, fin_to_nat_inj in H2.
  }
  destruct (decomp e) eqn :Hde.  
  rewrite Hde.
  rewrite Hde in H.
  apply dmap_pos in H as [[e1 σ1] [Hf H]].
  destruct e0; inv_head_step; 
  try by (rewrite dmap_dret; do 3 econstructor).
  - rewrite dmap_comp. do 5 econstructor; try by econstructor.
    apply (compose_inj eq eq eq).
    + unfold Inj.
      intros.
      inversion H.
      by apply Nat2Z.inj, fin_to_nat_inj in H2.
    + apply inj_fill.
  - rewrite dmap_comp. do 5 econstructor; try by econstructor.
    apply (compose_inj eq eq eq).
    + unfold Inj.
      intros.
      inversion H.
      by apply Nat2Z.inj, fin_to_nat_inj in H2.
    + apply inj_fill.
  - rewrite dmap_comp. do 5 econstructor; try by econstructor.
    apply (compose_inj eq eq eq).
    + unfold Inj.
      intros.
      inversion H1.
      by apply Nat2Z.inj, fin_to_nat_inj in H3.
    + apply inj_fill.
  - rewrite dmap_comp. right. right. unshelve (do 5 eexists _ => //). done.
  - rewrite dmap_comp. left.
    rewrite /laplace_rat. case_decide => //.
    by (rewrite dmap_dret; do 3 econstructor).
  - rewrite dmap_comp. right. right. unshelve do 5 eexists _ => //. done.
  - rewrite dmap_comp. left.
    rewrite /laplace_rat. case_decide => //.
    by (rewrite dmap_dret; do 3 econstructor).
  - rewrite dmap_comp. right. right. unshelve (do 5 eexists _ => //). done.
  - rewrite dmap_comp. left.
    rewrite /laplace_rat. case_decide => //.
    by (rewrite dmap_dret; do 3 econstructor).
Qed.

(* The first two branches of [prim_step_fin] have finite support.  (The third,
   [laplace_rat], one does not: [laplace_rat_pos] gives [laplace_rat num den loc z > 0]
   for *every* [z : Z] whenever [0 < IZR num / IZR den].) *)
Lemma prim_step_fin_supp e σ:
  (∃ ρ, prim_step e σ = dret ρ)
  ∨ (∃ n (g : (fin n) -> cfg), prim_step e σ = dmap g (dunif n)) ->
  ∃ L : list (mstate (lang_markov prob_lang)), ∀ ρ', step (e, σ) ρ' > 0 -> ρ' ∈ L.
Proof.
  simpl. intros [[ρ Hd] | [n [g Hd]]]; rewrite Hd.
  - exists [ρ]. intros ρ' Hp. apply dret_pos in Hp as ->. apply elem_of_cons. by left.
  - exists (g <$> enum (fin n)). intros ρ' Hp.
    apply dmap_pos in Hp as [m [-> _]].
    apply list_elem_of_fmap_2, elem_of_enum.
Qed.

(* [f] must be bounded on the support of [step (e, σ)]: the support can be
   countably infinite (the [laplace_rat] branch of [prim_step_fin]), so
   nonnegativity of [f] alone does not give summability. *)
Lemma pos_step_exExpval e σ f:
  (∀ ρ : mstate (lang_markov prob_lang), 0 <= f ρ) ->
  (∃ B, ∀ ρ : mstate (lang_markov prob_lang), step (e, σ) ρ > 0 -> f ρ <= B) ->
  ex_seriesC (λ ρ , step (e, σ) ρ * f ρ).
Proof.
  intros Hpos [B HB].
  eapply (ex_seriesC_le _ (λ ρ : mstate (lang_markov prob_lang), step (e, σ) ρ * Rmax B 0)).
  2: { apply ex_seriesC_scal_r. apply pmf_ex_seriesC. }
  intros ρ. split.
  { apply Rmult_le_pos; [apply pmf_pos | apply Hpos]. }
  destruct (Rlt_dec 0 (step (e, σ) ρ)).
  - apply Rmult_le_compat_l; [apply pmf_pos|].
    etrans; [apply HB; lra | apply Rmax_l].
  - replace (step (e, σ) ρ) with 0.
    { rewrite !Rmult_0_l. lra. }
    apply Rle_antisym; [apply pmf_pos | by apply Rnot_lt_le].
Qed.

Lemma bounded_finite_sup (h : nat -> R): 
  is_finite (Sup_seq h) ↔ ∃ r, ∀ x, h x <= r.
Proof.
  split.
  - rewrite is_finite_correct. intros [y Hs].
    specialize (sup_is_upper_bound h). rewrite Hs. intros.
    exists y. intros. apply H.
  - intros [r Hbound].
    destruct (Sup_seq h) eqn: Hss.
    + by rewrite /is_finite.
    + exfalso. 
      specialize (Sup_seq_correct (λ x : nat, h x)).
      rewrite Hss /is_sup_seq. intros.
      specialize (H r) as [m H].
      specialize (Hbound m). simpl in H. lra.
    + exfalso. 
      specialize (Sup_seq_correct (λ x : nat, h x)).
      rewrite Hss /is_sup_seq. intros.
      specialize (H (h 0%nat) 0%nat).
      simpl in H. lra.
Qed. 

(* A [Costfun] with a *global* bound on [cost].

   Such a bound is needed below because [prim_step] may have countably infinite
   support (the [laplace_rat] branch of [prim_step_fin]), in which case [ERT n]
   can be unbounded on that support and [SeriesC (λ ρ, step (e,σ) ρ * ERT n ρ)]
   need not converge at all.  A global bound on [cost] gives
   [ERT n ρ <= n * cost_max] uniformly in [ρ] ([ERT_le_Cmax]), restoring
   convergence.

   The hypothesis is satisfiable, see [BoundedCost_Cost1] below: the standard
   "one tick per step" model [Cost1] has bound 1 (so do [CostApp] and
   [CostRand]).  It does exclude [CostEntropy] and [CostTick], which are
   genuinely unbounded cost models. *)
Class BoundedCost (cf : Costfun prob_lang) := {
  cost_max : R;
  cost_le_max (e : language.expr prob_lang) : @cost prob_lang cf e <= cost_max;
}.

(* [BoundedCost] is satisfiable. *)
Definition BoundedCost_Cost1 : BoundedCost (Cost1 (Λ := prob_lang)).
Proof. refine (Build_BoundedCost _ 1 _). intros. simpl. lra. Defined.

Section ERT.
Context {costfun : Costfun prob_lang}.

Context `{!BoundedCost costfun}.

Lemma cost_bound_nonneg : 0 <= cost_max.
Proof. etrans; [apply (cost_nonneg (Val (LitV LitUnit))) | apply cost_le_max]. Qed.

Lemma ERT_val n e σ:
  is_Some (to_val e) ->
  ERT n (e, σ) = 0.
Proof using costfun.
  intros.
  inversion H.
  destruct n; auto.
  by rewrite /ERT H0.
Qed.

Lemma ERT_le_Cmax n ρ : ERT n ρ <= n * cost_max.
Proof.
  revert ρ. induction n as [|n IH]; intros [e σ].
  { simpl. lra. }
  destruct (to_val e) eqn: Hev.
  { rewrite ERT_val; [|by eexists].
    apply Rmult_le_pos; [apply pos_INR | apply cost_bound_nonneg]. }
  rewrite ERT_Sn; auto.
  trans (cost_max + n * cost_max).
  2: { rewrite S_INR. lra. }
  apply Rplus_le_compat; [apply cost_le_max|].
  trans (SeriesC (λ ρ : mstate (lang_markov prob_lang), step (e, σ) ρ * (n * cost_max))).
  - apply SeriesC_le.
    2: { apply ex_seriesC_scal_r, pmf_ex_seriesC. }
    intros ρ. split.
    + apply Rmult_le_pos; [apply pmf_pos | apply ERT_nonneg].
    + apply Rmult_le_compat_l; [apply pmf_pos | apply IH].
  - rewrite SeriesC_scal_r.
    rewrite -{2}(Rmult_1_l (n * cost_max)).
    apply Rmult_le_compat_r.
    + apply Rmult_le_pos; [apply pos_INR | apply cost_bound_nonneg].
    + apply pmf_SeriesC.
Qed.

Lemma ERT_n_exExpval n e σ:
  ex_seriesC (λ ρ , step (e, σ) ρ * ERT n ρ).
Proof.
  apply pos_step_exExpval.
  - apply ERT_nonneg.
  - exists (n * cost_max). intros ρ _. apply ERT_le_Cmax.
Qed.

Lemma ERT_mono e σ n: 
  ERT n (e, σ) <= ERT (S n) (e, σ).
Proof.
  revert e σ.
  induction n.
  { intros. apply ERT_nonneg. }
  
  intros. 
  destruct (to_val e) eqn: Hev.
  {
    simpl. by rewrite Hev.
  }
  rewrite !ERT_Sn; auto.
  apply Rplus_le_compat_l.
  apply SeriesC_le.
  2 : apply ERT_n_exExpval.
  intros.
  destruct n0.
  destruct (to_val e0) eqn: Hve.
  {
    rewrite !ERT_val; auto.
    by rewrite Rmult_0_r.
  }
  split.
  - apply Rmult_le_pos.
    + apply pmf_pos.
    + apply ERT_nonneg.
  - apply Rmult_le_compat_l.
    + apply pmf_pos.
    + by apply IHn.
Qed.

Lemma lim_ERT_ge e σ (x : nonnegreal) :
  Rbar_le (lim_ERT (e, σ)) x ->
  ∀ n, ERT n (e, σ) <= x.
Proof using costfun.
  rewrite /lim_ERT.
  intros.
  pose proof (sup_is_upper_bound (fun n => ERT n (e,σ)) n).
  apply (Rbar_le_fin (ERT n (pair e σ)) x).
  - apply cond_nonneg.
  - etrans.
    + simpl in *. apply H0.
    + apply H.
Qed.

Lemma lim_ERT_bge0 ρ:
  Rbar_le 0 (lim_ERT ρ).
Proof using costfun.
  intros.
  rewrite /lim_ERT.
  etrans.
  - apply rbar_le_rle. apply ERT_nonneg.
  - apply (sup_is_upper_bound (λ n : nat, ERT n _) 0).
Qed.

Lemma lim_ERT_ge0 ρ:
  0 <= (lim_ERT ρ).
Proof using costfun.
  intros.
  apply Rbar_0_le_to_Rle.
  apply lim_ERT_bge0.
Qed.

Lemma lim_ERT_fin_inv ρ:
  is_finite (lim_ERT ρ) ->
  ∀ ρ', (step ρ ρ' > 0 -> is_finite (lim_ERT ρ')).
Proof.
  (* 
  Proof by contradiction:
  assume that ERT_n(ρ') is not bounded for some
  step ρ ρ' > 0, then ERT_n(ρ) is not bounded.
  *)
  destruct (to_val ρ.1) eqn : Hv.
  {
    intros.
    destruct ρ.
    assert (step (e,s) ρ' = 0).
    {
      rewrite is_final_dzero; auto.
      rewrite /is_final /to_final. simpl. auto.
    } 
    lra.
  }
  rewrite bounded_finite_sup.
  intros.
  destruct (is_finite_dec (lim_ERT ρ')) as [HH | Hcontras]; auto.
  destruct H.
  rewrite bounded_finite_sup in Hcontras.
  exfalso.
  assert (∀ r: R, ∃ x : nat, r < ERT x ρ').
  {
    apply Classical_Pred_Type.not_ex_not_all.
    unfold not. intros. apply Hcontras. destruct H1.
    exists x0. apply Classical_Pred_Type.not_ex_not_all.
    unfold not. intros. apply H1. destruct H2.
    exists x1. by apply Rnot_le_lt in H2.
  }
  specialize H1 with (x / (step ρ ρ')) as [n H'].
  specialize H with (S n).
  eapply Rmult_lt_compat_r in H'.
  2: apply H0.
  rewrite Rdiv_def Rmult_assoc Rinv_l in H'.
  2: lra.
  rewrite Rmult_1_r in H'.
  destruct ρ, ρ'.
  rewrite ERT_Sn in H; auto.
  assert (ERT n (e0, s0) * step (e, s) (e0, s0) <= x).
  2: lra.
  trans (SeriesC (λ ρ : mstate (lang_markov prob_lang), step (e, s) ρ * ERT n ρ)).
  - rewrite Rmult_comm.
    apply (pos_series_le_one (λ ρ : mstate (lang_markov prob_lang), step (e, s) ρ * ERT n ρ)).
    + intros. apply Rmult_le_pos; auto. 
      apply ERT_nonneg.
    + apply ERT_n_exExpval.
  - etrans.
    2: apply H.
    rewrite Rplus_comm.
    apply Rplus_le_0_compat.
    apply cost_nonneg.
Qed.

(* The original statement is FALSE for an arbitrary [Costfun]: [step ρ] may have
   countably infinite support (a [laplace_rat] step), and then the successors can
   have unbounded (but individually finite, cf. [lim_ERT_fin_inv]) [lim_ERT]
   while [lim_ERT ρ] stays finite -- e.g. sample [z] and then run a loop of
   length [|z|]: the successor at [z] costs ~[|z|] while
   [SeriesC (λ z, laplace z * |z|) < ∞].  This already happens for [Cost1], so no
   restriction on the cost model can repair it; what is really needed is that the
   step has *finite support*, which is exactly the hypothesis of the original
   (now no longer valid) proof sketch.  [prim_step_fin_supp] discharges it for
   the two finite branches of [prim_step_fin]. *)
Lemma lim_ERT_bounded_inv ρ:
  (∃ L : list (mstate (lang_markov prob_lang)), ∀ ρ', step ρ ρ' > 0 -> ρ' ∈ L) ->
  is_finite (lim_ERT ρ) ->
  ∃ r, 0 <= r ∧ ∀ ρ', step ρ ρ' > 0 -> (lim_ERT ρ') <= r.
Proof using costfun.
  intros [L HL] _.
  destruct (list_bounded L (λ ρ', real (lim_ERT ρ'))) as [r [Hr0 Hr]].
  exists r. split; [done|].
  intros ρ' Hp. by apply Hr, HL.
Qed.

(* Satisfiability of the hypothesis of [lim_ERT_bounded_inv]: it holds at every
   configuration whose [prim_step] is a [dret] or a [dunif]-map, i.e. everywhere
   except at [laplace_rat] steps. *)
Corollary lim_ERT_bounded_inv_fin e σ:
  ((∃ ρ, prim_step e σ = dret ρ)
   ∨ (∃ n (g : (fin n) -> cfg), prim_step e σ = dmap g (dunif n))) ->
  is_finite (lim_ERT (e, σ)) ->
  ∃ r, 0 <= r ∧ ∀ ρ', step (e, σ) ρ' > 0 -> (lim_ERT ρ') <= r.
Proof using costfun.
  intros Hd Hfin.
  eapply lim_ERT_bounded_inv; [by apply prim_step_fin_supp | done].
Qed.


Definition lim_ERTNN ρ := mknonnegreal (lim_ERT ρ) (lim_ERT_ge0 ρ).

Lemma lim_ERT_exp_ge e σ (x : nonnegreal):
  to_val e = None ->
  Rbar_le (lim_ERT (e, σ)) x -> 
  ∀ n, SeriesC (λ ρ, step (e, σ) ρ * ERT n ρ) <= x.
Proof using costfun.
  intros. 
  apply (Rplus_le_reg_l (cost e)).
  rewrite -ERT_Sn; auto.
  etrans.
  - by apply lim_ERT_ge.
  - specialize (cost_nonneg e) as H'.
    lra.
Qed.

Lemma lim_ERT_fin_part e σ: 
  to_val e = None ->
  is_finite (lim_ERT (e, σ)) ->
  is_finite (Sup_seq (fun n => SeriesC (λ ρ, step (e, σ) ρ * ERT n ρ))).
Proof using costfun.
  intros. 
  rewrite bounded_finite_sup.
  destruct (lim_ERT (e, σ)) eqn : Hl;
  try by inversion H0.
  assert (0 <= r). {
    specialize (lim_ERT_bge0 (e, σ)). 
    by rewrite Hl.
  }
  set (rnn := mknonnegreal r H1).
  exists rnn.
  eapply (lim_ERT_exp_ge); auto.
  simpl. by rewrite Hl.
Qed.

(* 
  swap supremum and series using monotone convergence
*)
Lemma lim_ERT_rec e σ: 
  is_finite (lim_ERT (e, σ)) ->
  to_val e = None ->
  lim_ERT (e, σ) = cost e + SeriesC (λ ρ, step (e, σ) ρ * lim_ERT ρ)%R.
Proof.
  intros.
  rewrite /lim_ERT. 
  assert (Rbar_le (lim_ERT (e,σ)) (lim_ERTNN (e,σ))).
  {
    simpl. by rewrite H.
  }
  rewrite mon_sup_succ.
  2 : intros; by apply ERT_mono. 
  erewrite Sup_seq_ext.
  2 : { intros. by rewrite ERT_Sn. }
  erewrite Sup_seq_bounded_plus_l.
  2 : {
    intros. split.
    - apply SeriesC_ge_0'.
      intros. apply Rmult_le_pos.
      + apply pmf_pos.
      + apply ERT_nonneg.
    - by apply lim_ERT_exp_ge. 
  }
  rewrite (SeriesC_ext _ (fun ρ => step (e, σ) ρ *  Sup_seq (λ n : nat, (if bool_decide (0 < step (e, σ) ρ) then ERT n ρ else 0)))). 
  2: {
    intros.
    case_bool_decide; auto.
    replace (step _ _) with 0; try lra.
    apply Rle_antisym.
    - apply pmf_pos.
    - lra.
  }
  rewrite (SeriesC_ext _ (fun ρ => Sup_seq (λ n : nat, step (e, σ) ρ * (if bool_decide (0 < step (e, σ) ρ) then ERT n ρ else 0)))).
  2: {
    intros.
    rewrite Sup_seq_scal_l'.
    2: apply pmf_pos. 
    2: {
      case_bool_decide.
      - by eapply lim_ERT_fin_inv.
      - apply (is_finite_bounded 0 0).
        + apply (Sup_seq_minor_le _ _ 0). 
          reflexivity.
        + apply upper_bound_ge_sup. intro.
          reflexivity.
    }
    simpl. do 5 f_equal. 
  }
  erewrite SeriesC_ext.
  2 : {
    intros.
    erewrite Sup_seq_ext.
    { reflexivity. }
    intros. case_bool_decide.
    - reflexivity.
    - replace (step (e,σ) n) with 0.
      + simpl. by rewrite !Rmult_0_l.
      + apply Rle_antisym.
        { apply pmf_pos. }
        { lra. }
  }
  (* [SeriesC_Sup_seq_swap] only needs a bound *per point* [a], not a bound that
     is uniform in [a]; the pointwise bound follows from [lim_ERT_fin_inv], so
     no appeal to [lim_ERT_bounded_inv] is needed here. *)
  erewrite (SeriesC_Sup_seq_swap (lim_ERT (e,σ)) (fun n => SeriesC (λ ρ , step (e, σ) ρ * ERT n ρ))); auto.
  - intros.
    apply Rmult_le_pos; auto.
    apply ERT_nonneg.
  - intros. 
    apply Rmult_le_compat_l; auto.
    destruct a.
    apply ERT_mono.
  - intros a.
    destruct (Rle_dec (step (e,σ) a) 0).
    + exists 0. intros.
      replace (step (e,σ) a) with 0 by (apply Rle_antisym; [apply pmf_pos|done]).
      rewrite Rmult_0_l. lra.
    + apply Rnot_le_lt in n as Hst.
      pose proof (lim_ERT_fin_inv (e, σ) H a Hst) as Hfin.
      exists (real (lim_ERT a)).
      intros.
      rewrite -(Rmult_1_l (real (lim_ERT a))).
      apply Rmult_le_compat; auto.
      { apply ERT_nonneg. }
      {
        destruct a.
        specialize (lim_ERT_ge e0 s (mknonnegreal _ (lim_ERT_ge0 (e0, s)))). simpl.
        intros Hle. apply Hle.
        by rewrite -Hfin.
      }
  - intros. apply SeriesC_correct.
    apply ERT_n_exExpval.
  - intros. 
    rewrite /lim_ERT mon_sup_succ. 
    2 : apply ERT_mono.
    erewrite Sup_seq_ext.
    2 : { intros. rewrite ERT_Sn; auto. }
    erewrite Sup_seq_bounded_plus_l.
    2 : {
      intros. split.
      - apply SeriesC_ge_0'.
        intros. apply Rmult_le_pos.
        + apply pmf_pos.
        + apply ERT_nonneg.
      - by apply lim_ERT_exp_ge. 
    }
    trans (Sup_seq (λ x0 : nat, SeriesC (λ ρ : mstate (lang_markov prob_lang), step (e, σ) ρ * ERT x0 ρ))).
    + rewrite -rbar_le_rle. 
      pose proof (lim_ERT_fin_part e σ H0 H).
      rewrite /is_finite in H2. rewrite H2.
      eapply (is_sup_seq_major (λ x0 : nat, SeriesC (λ ρ : mstate (lang_markov prob_lang), step (e, σ) ρ * ERT x0 ρ))). 
      apply Sup_seq_correct.
    + rewrite Rplus_comm. 
      apply Rplus_le_0_compat. 
      apply cost_nonneg.
Qed.

Lemma ERT_pure n e σ σ':
  is_pure e = true ->
  ERT n (e, σ) = ERT n (e, σ'). 
Proof.
  intros.
  revert n e σ σ' H.
  induction n; auto.
  intros. simpl.
  destruct (language.to_val e) eqn: He; rewrite He; auto.
  f_equal. 
  rewrite !fubini_pos_seriesC_prod_rl; 
  try apply ERT_n_exExpval.
  2 : {
    intros. 
    apply Rmult_le_pos.
    - apply pmf_pos.
    - apply ERT_nonneg.
  }
  2 : {
    intros. 
    apply Rmult_le_pos.
    - apply pmf_pos.
    - apply ERT_nonneg.
  }
  rewrite (SeriesC_ext 
    (λ b : language.state prob_lang, _) 
    (λ b, if bool_decide (b = σ) then SeriesC (λ a , step (e, σ) (a, b) * ERT n (a, b)) else 0)).
  2: {
    intros.
    case_bool_decide; auto.
    apply SeriesC_0.
    intros. apply Rmult_eq_0_compat_r.
    destruct (Rle_decision (step (e, σ) (x, n0)) 0).
    { by apply Rle_antisym. }
    exfalso. apply H0. 
    symmetry.
    apply (pure_state_step e x); auto. 
    by apply Rnot_le_gt.
  }
  rewrite (SeriesC_ext 
    (λ b : state, _) 
    (λ b, if bool_decide (b = σ') then SeriesC (λ a , step (e, σ') (a, b) * ERT n (a, b)) else 0)).
  2: {
    intros.
    case_bool_decide; auto.
    apply SeriesC_0.
    intros. apply Rmult_eq_0_compat_r.
    destruct (Rle_decision (step (e, σ') (x, n0)) 0).
    { by apply Rle_antisym. }
    exfalso. apply H0. 
    symmetry.
    apply (pure_state_step e x); auto. 
    by apply Rnot_le_gt.
  }
  rewrite !(SeriesC_singleton_dependent).
  apply SeriesC_ext.
  intros.
  rewrite (pure_step_state _ _ σ' σ); auto.
  destruct (Rle_decision (step (e, σ) (n0, σ)) 0).
  - epose proof (Rle_antisym _ _ r _). 
    rewrite H0. real_solver.
    Unshelve. auto.
  - erewrite IHn.
    { rewrite (pure_step_state _ n0 σ σ' H). auto. }
    eapply pure_step_inv.
    { apply H. }
    { apply Rnot_le_gt. apply n1. }
Qed.

Lemma lim_ERT_pure e σ σ':
  is_pure e = true ->
  lim_ERT (e, σ) = lim_ERT (e, σ').
Proof.
  intros.
  rewrite /lim_ERT. 
  apply Sup_seq_ext.
  intros. f_equal. by apply ERT_pure. 
Qed.

(* For a pure expression a bound on [lim_ERT] over the successors at one state
   transfers to any other state. *)
Lemma pure_lim_ERT_bound_state e σ σ' r:
  is_pure e = true ->
  (∀ ρ, step (e, σ) ρ > 0 -> lim_ERT ρ <= r) ->
  (∀ ρ, step (e, σ') ρ > 0 -> lim_ERT ρ <= r).
Proof.
  intros Hp Hb [e2 σ2] Hs.
  assert (σ2 = σ') as -> by (symmetry; by eapply pure_state_step).
  assert (is_pure e2 = true) as Hp2 by (eapply pure_step_inv; [apply Hp | apply Hs]).
  rewrite (lim_ERT_pure e2 σ' σ); auto.
  apply Hb.
  by erewrite pure_step_state.
Qed.

End ERT.

Section Complete.

Context (costfun : Costfun prob_lang).
Context `{!BoundedCost costfun}.
Context `{!tachisGS Σ costfun}.

Notation σ₀ := {| heap := ∅; tapes := ∅; tapes_laplace := ∅ |}.

(* the expression have to be well-typed*)
CoInductive ReducibleInv : (expr * state) -> Prop:=
  | RINeverStuck e σ:
      reducible (e, σ) ->
      (∀ e' σ', step (e, σ) (e', σ') > 0 -> ReducibleInv (e', σ')) -> 
      ReducibleInv (e, σ).

(* [ERTBounded ρ]: at every configuration reachable from [ρ], [lim_ERT] is
   *uniformly bounded* on the successors.

   This is exactly the content that [lim_ERT_bounded_inv] used to (wrongly)
   claim for free.  It cannot be derived: with a [laplace_rat] step the
   successors can have unbounded -- although individually finite, cf.
   [lim_ERT_fin_inv] -- [lim_ERT] while [lim_ERT ρ] itself is finite.  It also
   cannot be dropped, because [ERM]/[ERM_adv_comp] of [tachis] *requires* the
   credit assignment [X2] to satisfy [∃ r, ∀ ρ, X2 ρ <= r]
   (see [ert_weakestpre.v], [ERM_unfold]).

   It is a coinductive invariant so that it is available at every step of the
   Löb induction below.  [ERTBounded_irreducible] and [ERTBounded_step] show it
   is satisfiable (and in particular that it holds for any program all of whose
   reachable steps have finite support, i.e. any laplace-free program). *)
CoInductive ERTBounded : (expr * state) -> Prop :=
  | ERTB e σ:
      (∃ r, ∀ ρ, step (e, σ) ρ > 0 -> lim_ERT ρ <= r) ->
      (∀ ρ, step (e, σ) ρ > 0 -> ERTBounded ρ) ->
      ERTBounded (e, σ).

Lemma ERTBounded_here ρ:
  ERTBounded ρ -> ∃ r, ∀ ρ', step ρ ρ' > 0 -> lim_ERT ρ' <= r.
Proof using costfun. by inversion 1. Qed.

Lemma ERTBounded_next ρ:
  ERTBounded ρ -> ∀ ρ', step ρ ρ' > 0 -> ERTBounded ρ'.
Proof using costfun. by inversion 1. Qed.

(* Satisfiability, part 1: every irreducible configuration (e.g. a value)
   satisfies [ERTBounded]. *)
Lemma ERTBounded_irreducible ρ:
  irreducible ρ -> ERTBounded ρ.
Proof using costfun.
  intros Hirr. destruct ρ as [e σ]. constructor.
  - exists 0. intros ρ' Hs. rewrite Hirr in Hs. lra.
  - intros ρ' Hs. rewrite Hirr in Hs. lra.
Qed.

(* Satisfiability, part 2: [ERTBounded] is closed under taking a step with
   finite support.  Together with [ERTBounded_irreducible] this establishes
   [ERTBounded] for every program whose reachable steps all have finite support
   -- i.e. every program that does not sample from [laplace_rat]; cf.
   [prim_step_fin_supp]. *)
Lemma ERTBounded_step ρ:
  (∃ L : list (mstate (lang_markov prob_lang)), ∀ ρ', step ρ ρ' > 0 -> ρ' ∈ L) ->
  (∀ ρ', step ρ ρ' > 0 -> ERTBounded ρ') ->
  ERTBounded ρ.
Proof using costfun.
  intros [L HL] Hnext. destruct ρ as [e σ]. constructor; [|done].
  destruct (list_bounded L (λ ρ', real (lim_ERT ρ'))) as [r [_ Hr]].
  exists r. intros ρ' Hs. by apply Hr, HL.
Qed.

(* Coinduction principle: any step-closed set of configurations whose steps have
   finite support is contained in [ERTBounded]. *)
Lemma ERTBounded_coind (P : (expr * state) -> Prop):
  (∀ ρ, P ρ -> ∃ L : list (mstate (lang_markov prob_lang)), ∀ ρ', step ρ ρ' > 0 -> ρ' ∈ L) ->
  (∀ ρ ρ', P ρ -> step ρ ρ' > 0 -> P ρ') ->
  ∀ ρ, P ρ -> ERTBounded ρ.
Proof using costfun.
  intros Hfin Hstep. cofix IH. intros [e σ] HP.
  constructor.
  - destruct (Hfin _ HP) as [L HL].
    destruct (list_bounded L (λ ρ', real (lim_ERT ρ'))) as [r [_ Hr]].
    exists r. intros ρ' Hs. by apply Hr, HL.
  - intros ρ' Hs. apply IH. by eapply Hstep.
Qed.

(* [ReducibleInv] must be *coinductive*.  Declared inductively (as it originally
   was) every derivation is a well-founded tree, while [reducible (e, σ)] always
   supplies a successor carrying a strictly smaller derivation; hence the
   inductive version is uninhabited and [wp_ERT_complete_pure] was vacuously
   true.  The coinductive reading is the intended one ("the program never gets
   stuck") and is inhabited, see [ReducibleInv_coind] / [ReducibleInv_Omega]. *)

(* Coinduction principle: any step-closed set of reducible configurations is
   contained in [ReducibleInv]. *)
Lemma ReducibleInv_coind (P : (expr * state) -> Prop):
  (∀ ρ, P ρ -> reducible ρ) ->
  (∀ ρ ρ', P ρ -> step ρ ρ' > 0 -> P ρ') ->
  ∀ ρ, P ρ -> ReducibleInv ρ.
Proof using Type.
  intros Hred Hstep. cofix IH. intros [e σ] HP.
  constructor.
  - by apply Hred.
  - intros e' σ' Hs. apply IH. by eapply Hstep.
Qed.

Theorem wp_ERT_complete_pure (e : expr):
  ReducibleInv (e, σ₀) ->
  is_pure e = true ->
  is_finite (lim_ERT (e, σ₀)) ->
  ERTBounded (e, σ₀) ->
  ⧖ (lim_ERT (e, σ₀)) -∗ WP e {{ v, True }}.
Proof.
  iLöb as "IH" forall (e).
  iIntros "%H%Hp%Hlim%Hbnd Hc".
  destruct (ERTBounded_here _ Hbnd) as [rb Hrb].
  destruct ( language.to_val e) eqn: He.
  { iIntros. apply of_to_val in He as <-. by wp_pures. }
  inversion H; subst.
  iApply wp_lift_step_fupd_ERM; auto.
  iIntros "%% [Hs Hca]". 
  iDestruct (etc_supply_bound' with "Hca Hc") as "%".
  do 3 destruct H0.
  iApply fupd_mask_intro.
  { set_solver. }
  iIntros "Hclose".
  iApply ERM_adv_comp. simpl.
  iExists (fun ρ => if bool_decide (step (e, σ1) ρ > 0) then (x0 + lim_ERTNN ρ)%NNR else 0%NNR).
  iSplitR.
  { 
    iPureIntro. 
    by eapply pure_reducible.
  }
  iSplitR.
  {
    iPureIntro.
    intros. simpl.
    case_bool_decide; simpl; try lra. 
    apply Rplus_le_le_0_compat; auto.
    - apply cond_nonneg.
    - apply lim_ERT_ge0.
  }
  iSplitR.
  {
    iPureIntro.
    pose proof (Rmax_r rb 0) as Hr1.
    assert (∀ ρ, step (e, σ1) ρ > 0 -> lim_ERT ρ <= Rmax rb 0) as Hr2.
    { intros ρ Hs.
      etrans; [by eapply (pure_lim_ERT_bound_state e σ₀ σ1 rb) | apply Rmax_l]. }
    exists (x0 + Rmax rb 0). intros.
    case_bool_decide.
    - simpl. specialize (Hr2 ρ H4).
      lra.
    - simpl. apply Rplus_le_le_0_compat; auto.
      apply cond_nonneg.
  }
  iSplitR.
  {
    iPureIntro.
    erewrite SeriesC_ext.
    2: {
      intros.
      case_bool_decide.
      - reflexivity.
      - simpl in *. 
        apply Rnot_gt_le in H4.
        pose proof (pmf_pos (prim_step e σ1) n).
        assert ((prim_step e σ1 n) = 0); try real_solver.
        rewrite H6. real_solver.
    }
    erewrite SeriesC_ext.
    2: intros; by rewrite Rmult_plus_distr_l.
    rewrite SeriesC_plus.
    2: apply ex_seriesC_scal_r, pmf_ex_seriesC.
    2: { apply pos_step_exExpval; [apply lim_ERT_ge0|].
         exists (Rmax rb 0). intros ρ Hs.
         etrans; [by eapply (pure_lim_ERT_bound_state e σ₀ σ1 rb) | apply Rmax_l]. }
    rewrite SeriesC_scal_r. 
    rewrite H0. simpl.
    rewrite (Rplus_comm (SeriesC _ * _) _) -Rplus_assoc. 
    apply Rplus_le_compat.
    2: {
      rewrite <-(Rmult_1_l x0) at 2.
      apply Rmult_le_compat_r. 
      - apply cond_nonneg.
      - apply pmf_SeriesC.
    }
    rewrite H1.
    rewrite (lim_ERT_pure _ _ σ1); auto.
    rewrite lim_ERT_rec; auto.
    2: by rewrite (lim_ERT_pure _ _ σ1) in Hlim.
    by simpl.
  }
  iIntros.
  case_bool_decide; try (simpl in *; by lra).
  iMod (etc_supply_decrease with "Hca Hc") as (????) "Hca".
  replace (nonneg x0 + nonneg (lim_ERTNN (costfun := costfun) (e2, σ2)))%R with (nonneg (x0 + lim_ERTNN(e2, σ2)))%NNR; [|by simpl].
  replace x3 with x0 in *. 2: {
    apply nnreal_ext.
    eapply (Rplus_eq_reg_r (lim_ERT (e, σ₀))).
    rewrite <- H7 at 2. rewrite -H1.
    simpl in *.
    replace (nonneg x0 + nonneg x)%R with(nonneg (x0 + x)%NNR); [|by simpl].
    replace (nonneg x3 + nonneg x2)%R with(nonneg (x3 + x2)%NNR); [|by simpl].
    rewrite nnreal_plus_comm.
    rewrite -H0 -H6 //.
  }
  iMod (etc_supply_increase x0 (lim_ERTNN (e2, σ2)) with "[Hca]") as "(%x4&Hca&%&Hc)"; try lra; auto.
  { simpl. apply lim_ERT_ge0. }
  iModIntro.
  iNext.
  iMod "Hclose".
  iApply fupd_mask_intro.
  { set_solver. }
  apply (pure_state_step) in H5 as H'5; auto.
  subst σ2.
  iIntros.
  iFrame.
  iSplitL "Hca".
  {
    iApply (etc_supply_irrel with "Hca").
    simpl. real_solver.
  }
  iApply "IH".
  - iPureIntro. 
    eapply H3.
    erewrite pure_step_state; auto.
    apply H5.
  - iPureIntro. 
    eapply pure_step_inv.
    + apply Hp.
    + apply H5.
  - iPureIntro.
    eapply lim_ERT_fin_inv.
    + apply Hlim.
    + erewrite pure_step_state in H5; auto. 
      simpl in H5. apply H5.
  - iPureIntro.
    eapply ERTBounded_next.
    + apply Hbnd.
    + erewrite pure_step_state; auto.
      apply H5.
  - erewrite lim_ERT_pure; auto.
    eapply pure_step_inv.
    + apply Hp.
    + apply H5.
  Unshelve.
  apply 0. (* Where did that come from ??? *)
Qed.

End Complete.

(* ------------------------------------------------------------------------- *)
(* Satisfiability of the hypotheses added above, at a concrete program.       *)
(* ------------------------------------------------------------------------- *)

(* A self-reproducing diverging term: [Ω --> Ω] deterministically. *)
Definition Omega : expr :=
  App (Val (RecV "f" "x" (App (Var "f") (Var "x")))) (Val (LitV LitUnit)).

Lemma head_step_Omega σ : ectx_language.head_step Omega σ = dret (Omega, σ).
Proof. done. Qed.

Lemma prim_step_Omega σ : prim_step Omega σ = dret (Omega, σ).
Proof.
  assert (head_reducible Omega σ) as Hr.
  { exists (Omega, σ). rewrite head_step_Omega dret_1_1 //. lra. }
  rewrite (head_prim_step_eq _ _ Hr). apply head_step_Omega.
Qed.

Lemma step_Omega_inv σ ρ : step (Omega, σ) ρ > 0 -> ρ = (Omega, σ).
Proof. simpl. rewrite prim_step_Omega. apply dret_pos. Qed.

Lemma reducible_Omega σ : reducible (Omega, σ).
Proof.
  exists (Omega, σ). simpl. rewrite prim_step_Omega dret_1_1 //. lra.
Qed.

(* [ReducibleInv] is inhabited (with the coinductive reading). *)
Lemma ReducibleInv_Omega σ : ReducibleInv (Omega, σ).
Proof.
  apply (ReducibleInv_coind (λ ρ, ρ = (Omega, σ))); [| |done].
  - intros ? ->. apply reducible_Omega.
  - intros ?? -> Hs. by apply step_Omega_inv.
Qed.

(* [ERTBounded] is inhabited, for any cost model. *)
Lemma ERTBounded_Omega (cf : Costfun prob_lang) σ : ERTBounded cf (Omega, σ).
Proof.
  apply (ERTBounded_coind cf (λ ρ, ρ = (Omega, σ))); [| |done].
  - intros ? ->. exists [(Omega, σ)]. intros ρ' Hs.
    apply step_Omega_inv in Hs as ->. apply elem_of_cons. by left.
  - intros ?? -> Hs. by apply step_Omega_inv.
Qed.

Lemma is_pure_Omega : is_pure Omega = true.
Proof. done. Qed.

(* If the cost model charges nothing for [Omega] then [Omega] diverges at zero
   expected cost, so its [lim_ERT] is finite. *)
Lemma ERT_Omega (cf : Costfun prob_lang) n σ :
  @cost prob_lang cf Omega = 0 -> @ERT cf n (Omega, σ) = 0.
Proof.
  intros Hc. induction n as [|n IH]; [done|].
  rewrite ERT_Sn; [|done].
  rewrite Hc Rplus_0_l.
  apply SeriesC_0. intros ρ.
  destruct (Rlt_dec 0 (step (Omega, σ) ρ)) as [Hp|Hp].
  - apply step_Omega_inv in Hp as ->. rewrite IH. lra.
  - replace (step (Omega, σ) ρ) with 0; [lra|].
    apply Rle_antisym; [apply pmf_pos | by apply Rnot_lt_le].
Qed.

Lemma lim_ERT_Omega (cf : Costfun prob_lang) σ :
  @cost prob_lang cf Omega = 0 -> is_finite (@lim_ERT cf (Omega, σ)).
Proof.
  intros Hc. rewrite /lim_ERT bounded_finite_sup.
  exists 0. intros n. rewrite (ERT_Omega cf n σ Hc). lra.
Qed.

(* [BoundedCost] holds for the standard bounded models.  ([Cost1] is
   [BoundedCost_Cost1] above; here is [CostRand], which in addition charges
   nothing for [Omega].) *)
Lemma at_redex_le (f : expr → R) (r : R) e (x : R):
  (∀ e', f e' <= r) →
  at_redex f e = Some x -> x <= r.
Proof.
  intros Hbound. revert x.
  induction e; simpl; intros; try done; repeat case_match; naive_solver.
Qed.

Definition BoundedCost_CostRand : BoundedCost CostRand.
Proof.
  refine (Build_BoundedCost _ 1 _). intros e. simpl.
  destruct (at_redex cost_rand e) as [x|] eqn: He; simpl; [|lra].
  eapply at_redex_le; [|apply He]. intros []; simpl; lra.
Defined.

Lemma cost_CostRand_Omega : @cost prob_lang CostRand Omega = 0.
Proof. done. Qed.

(* All the hypotheses of [wp_ERT_complete_pure] -- including the two added by
   this repair, [BoundedCost] on the cost model and [ERTBounded] on the
   configuration -- are jointly satisfiable, at [CostRand] and [Omega]. *)
Lemma wp_ERT_complete_pure_hyps_satisfiable σ :
  (∀ e : language.expr prob_lang, @cost prob_lang CostRand e <= 1)
  ∧ ReducibleInv (Omega, σ)
  ∧ is_pure Omega = true
  ∧ is_finite (@lim_ERT CostRand (Omega, σ))
  ∧ ERTBounded CostRand (Omega, σ).
Proof.
  split; [apply (@cost_le_max CostRand BoundedCost_CostRand)|].
  split; [apply ReducibleInv_Omega|].
  split; [apply is_pure_Omega|].
  split; [by apply lim_ERT_Omega, cost_CostRand_Omega|].
  apply ERTBounded_Omega.
Qed.
