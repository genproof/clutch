From stdpp Require Import sorting.
From clutch.common Require Import inject.
From clutch.eris Require Import eris.
From clutch.eris.lib Require Import list.
Set Default Proof Using "Type*".

Section in_place_quicksort.

  Import list.

  Local Notation sorted := (StronglySorted Nat.le).

  Context `{!erisGS Σ}.

  Definition swap :=
    (λ: "arr" "a" "b",
        let: "tmp" := !("arr" +ₗ "a") in
        ("arr" +ₗ "a") <- !("arr" +ₗ "b") ;;
        ("arr" +ₗ "b") <- "tmp")%V.

  Definition swapped `{T: Type} `{!Inhabited T} (a b : nat) A : list T
    := <[a := (A !!! b)]> $ <[b := (A !!! a)]> A.

  Lemma swap_spec arr (A : list val) (a b : nat) :
    ⊢ {{{ (arr ↦∗ A) ∗ ⌜(a < (length A))%nat⌝ ∗ ⌜(b < (length A))%nat⌝ }}}
        swap #arr #a #b
      {{{ v, RET v; ((arr ↦∗ (swapped a b A)))}}}.
  Proof.
    iIntros (Φ) "!> (Harr & %Ha & %Hb) HΦ". rewrite /swap. wp_pures.
    wp_apply (wp_load_offset with "Harr"); [by apply list_lookup_lookup_total_lt|].
    iIntros "Harr". wp_pures.
    wp_apply (wp_load_offset with "Harr"); [by apply list_lookup_lookup_total_lt|].
    iIntros "Harr". wp_pure.
    wp_apply (wp_store_offset with "Harr"); [by apply lookup_lt_is_Some_2|].
    iIntros "Harr". wp_pures.
    wp_apply (wp_store_offset with "Harr");
      [apply lookup_lt_is_Some_2; rewrite length_insert; lia|].
    iIntros "Harr". iApply "HΦ". rewrite /swapped.
    destruct (decide (a = b)) as [->|Hne]; [done|].
    by rewrite list_insert_insert_ne.
  Qed.

  Definition prefix_parted_l (A : list nat) (len_left pivot_v: nat) : Prop
    := Forall (fun v => (v <= pivot_v)%nat) (take len_left A).

  Definition prefix_parted_r (A : list nat) (len_left next pivot_v: nat) : Prop
    := Forall (fun v => (v > pivot_v)%nat) (drop len_left (take next A)).

  Definition prefix_sorted (A : list nat) (len_left next pivot_v: nat) : Prop
    := prefix_parted_l A len_left pivot_v /\ prefix_parted_r A len_left next pivot_v.

  Definition in_place_pivot
    := (λ: "arr" "len" "pivot",
          (* Swap pivot with the last element *)
          swap "arr" "pivot" ("len" - #1) ;;
          let: "pivot_v" := !("arr" +ₗ ("len" - #1)) in

          let: "len_left" := ref #0 in
          (* rec inv.
                len_left < next <= len - 1
                for all 0 <= i < len_left, (arr[i] <= pivot)
                for all len_left <= i < next, (arr[i] > pivot)
                ⇒ if (next = len - 1), array is of the form [less than pivot, greater than pivot, pivot]
          *)
          (rec: "swap_next" "next" :=
             if: ("next" = ("len" - #1))
                then #()
                else (
                    if: (!("arr" +ₗ "next") ≤ "pivot_v")
                      then
                        (* next belongs in the left list *)
                        swap "arr" "next" !"len_left" ;;
                        "len_left" <- !"len_left" + #1 ;;
                        "swap_next" ("next" + #1)
                      else
                        "swap_next" ("next" + #1)))
          #0 ;;

          (* Swap pivot back into the right spot*)
          swap "arr" !("len_left") ("len" - #1) ;;
          !"len_left")%V.

  Definition pivot_correct (A : list nat) pivot len_left : Prop :=
    prefix_parted_l A len_left (A !!! pivot) /\
    prefix_parted_r A (S len_left) (length A) (A !!! pivot).

  Definition refl_values A : list val := fmap (fun (n: nat) => #n) A.

  (** * Helper lemmas about [swapped] and [refl_values] *)

  Lemma swapped_length `{T: Type} `{!Inhabited T} (a b : nat) (A : list T) :
    length (swapped a b A) = length A.
  Proof. rewrite /swapped !length_insert //. Qed.

  Lemma swapped_perm `{T: Type} `{!Inhabited T} (a b : nat) (A : list T) :
    (a < length A)%nat → (b < length A)%nat → swapped a b A ≡ₚ A.
  Proof.
    intros Ha Hb. rewrite /swapped.
    apply (Permutation_insert_swap _ b a); by apply list_lookup_lookup_total_lt.
  Qed.

  Lemma swapped_lookup_total_ne `{T: Type} `{!Inhabited T} (a b i : nat) (A : list T) :
    i ≠ a → i ≠ b → swapped a b A !!! i = A !!! i.
  Proof. intros ??. rewrite /swapped !list_lookup_total_insert_ne //. Qed.

  Lemma swapped_lookup_total_l `{T: Type} `{!Inhabited T} (a b : nat) (A : list T) :
    (a < length A)%nat → swapped a b A !!! a = A !!! b.
  Proof.
    intros Ha. rewrite /swapped list_lookup_total_insert_eq;
      [done | rewrite length_insert; done].
  Qed.

  Lemma swapped_lookup_total_r `{T: Type} `{!Inhabited T} (a b : nat) (A : list T) :
    (b < length A)%nat → swapped a b A !!! b = A !!! a.
  Proof.
    intros Hb. destruct (decide (a = b)) as [->|Hne].
    - rewrite /swapped list_lookup_total_insert_eq;
        [done | rewrite length_insert; done].
    - rewrite /swapped list_lookup_total_insert_ne //.
      rewrite list_lookup_total_insert_eq //.
  Qed.

  Lemma refl_values_length (A : list nat) : length (refl_values A) = length A.
  Proof. rewrite /refl_values length_fmap //. Qed.

  Lemma refl_values_lookup_total (A : list nat) (i : nat) :
    (i < length A)%nat → refl_values A !!! i = #(A !!! i : nat).
  Proof. intros Hi. rewrite /refl_values list_lookup_total_fmap //. Qed.

  Lemma refl_values_swapped (A : list nat) (a b : nat) :
    (a < length A)%nat → (b < length A)%nat →
    swapped a b (refl_values A) = refl_values (swapped a b A).
  Proof.
    intros Ha Hb. rewrite /swapped /refl_values !list_fmap_insert.
    rewrite !(list_lookup_total_fmap (fun (n : nat) => #n)) //.
  Qed.

  (** Pointwise characterisations of the [Forall]-over-slice predicates used by
      [prefix_parted_l] / [prefix_parted_r]. *)

  Lemma lookup_total_take_lt `{T: Type} `{!Inhabited T} (n i : nat) (L : list T) :
    (i < n)%nat → take n L !!! i = L !!! i.
  Proof. intros. rewrite !list_lookup_total_alt lookup_take_lt //. Qed.

  Lemma Forall_take_total `{T: Type} `{!Inhabited T} (P : T → Prop) (n : nat) (L : list T) :
    Forall P (take n L) ↔ (∀ i, (i < n)%nat → (i < length L)%nat → P (L !!! i)).
  Proof.
    rewrite Forall_lookup_total length_take. split.
    - intros H i Hn HL. rewrite -(lookup_total_take_lt n) //. apply H. lia.
    - intros H i Hi. rewrite lookup_total_take_lt; [|lia]. apply H; lia.
  Qed.

  Lemma lookup_total_drop `{T: Type} `{!Inhabited T} (m j : nat) (L : list T) :
    drop m L !!! j = L !!! (m + j).
  Proof. rewrite !list_lookup_total_alt lookup_drop //. Qed.

  Lemma Forall_drop_take_total `{T: Type} `{!Inhabited T} (P : T → Prop) (m n : nat) (L : list T) :
    Forall P (drop m (take n L)) ↔
      (∀ i, (m ≤ i)%nat → (i < n)%nat → (i < length L)%nat → P (L !!! i)).
  Proof.
    rewrite Forall_lookup_total length_drop length_take. split.
    - intros H i Hm Hn HL.
      specialize (H (i - m) ltac:(lia)).
      rewrite lookup_total_drop lookup_total_take_lt in H; [|lia].
      by replace (m + (i - m))%nat with i in H by lia.
    - intros H i Hi.
      rewrite lookup_total_drop lookup_total_take_lt; [|lia].
      apply H; lia.
  Qed.

  (** The loop invariant of the partitioning loop of [in_place_pivot]:
      [B] is a permutation of the array [A0] obtained after moving the pivot to
      the last slot, every entry strictly below [ll] is [<= pv], and every entry
      in [[ll, next)] is [> pv]. *)
  Lemma in_place_pivot_loop_spec arr lref (N pv : nat) (A0 : list nat) :
    ⊢ ∀ (next ll : nat) (B : list nat),
      ⌜(0 < N)%nat⌝ -∗
      ⌜length B = N⌝ -∗
      ⌜B ≡ₚ A0⌝ -∗
      ⌜(ll ≤ next)%nat⌝ -∗
      ⌜(next ≤ N - 1)%nat⌝ -∗
      ⌜B !!! (N - 1) = pv⌝ -∗
      ⌜prefix_parted_l B ll pv⌝ -∗
      ⌜prefix_parted_r B ll next pv⌝ -∗
      arr ↦∗ (refl_values B) -∗
      lref ↦ #ll -∗
      WP ((rec: "swap_next" "next" :=
             if: ("next" = #N - #1)
               then #()
               else (
                   if: (!(#arr +ₗ "next") ≤ #pv)
                     then
                       swap #arr "next" !#lref ;;
                       #lref <- !#lref + #1 ;;
                       "swap_next" ("next" + #1)
                     else
                       "swap_next" ("next" + #1)))%V #next)
        {{ _, ∃ (B' : list nat) (ll' : nat),
                arr ↦∗ (refl_values B') ∗ lref ↦ #ll' ∗
                ⌜length B' = N⌝ ∗ ⌜B' ≡ₚ A0⌝ ∗ ⌜(ll' ≤ N - 1)%nat⌝ ∗
                ⌜B' !!! (N - 1) = pv⌝ ∗
                ⌜prefix_parted_l B' ll' pv⌝ ∗
                ⌜prefix_parted_r B' ll' (N - 1) pv⌝ }}.
  Proof.
    iLöb as "IH".
    iIntros (next ll B) "%HN %Hlen %Hperm %Hlln %Hnext %HpvN %Hl %Hr Harr Hlref".
    rewrite /prefix_parted_l in Hl. rewrite /prefix_parted_r in Hr.
    pose proof (proj1 (Forall_take_total (fun v => (v <= pv)%nat) ll B) Hl) as Hl'.
    pose proof (proj1 (Forall_drop_take_total (fun v => (v > pv)%nat) ll next B) Hr) as Hr'.
    clear Hl Hr. rename Hl' into Hl. rename Hr' into Hr.
    wp_pures.
    case_bool_decide as Hdec.
    - (* the loop is finished: next = N - 1 *)
      assert (next = N - 1)%nat as -> by (inversion Hdec; lia).
      wp_pures.
      iModIntro. iExists B, ll. iFrame.
      iPureIntro. repeat split; try done; try lia.
      + rewrite /prefix_parted_l. by apply Forall_take_total.
      + rewrite /prefix_parted_r. by apply Forall_drop_take_total.
    - (* one more element to look at *)
      assert (next < N - 1)%nat as Hnext'.
      { destruct (decide (next = N - 1)%nat) as [->|?]; [|lia].
        exfalso. apply Hdec. do 3 f_equal. lia. }
      wp_pures.
      wp_apply (wp_load_offset with "Harr").
      { apply list_lookup_lookup_total_lt. rewrite refl_values_length. lia. }
      iIntros "Harr". rewrite refl_values_lookup_total; last lia.
      wp_pures.
      case_bool_decide as Hle.
      + (* B !!! next <= pv : it belongs on the left *)
        wp_pures.
        wp_load.
        wp_apply (swap_spec with "[$Harr]").
        { iPureIntro. rewrite refl_values_length. split; lia. }
        iIntros (?) "Harr".
        rewrite refl_values_swapped; [|lia|lia].
        wp_pures.
        wp_load.
        wp_pures.
        wp_store.
        replace (Z.of_nat ll + 1)%Z with (Z.of_nat (S ll)) by lia.
        wp_pure.
        replace (Z.of_nat next + 1)%Z with (Z.of_nat (S next)) by lia.
        iApply ("IH" $! (S next) (S ll) (swapped next ll B)
                 with "[] [] [] [] [] [] [] [] Harr Hlref").
        * done.
        * iPureIntro. by rewrite swapped_length.
        * iPureIntro. rewrite swapped_perm; [done|lia|lia].
        * iPureIntro. lia.
        * iPureIntro. lia.
        * iPureIntro. rewrite swapped_lookup_total_ne; [done|lia|lia].
        * iPureIntro. rewrite /prefix_parted_l. apply Forall_take_total.
          intros i Hi1 Hi2. rewrite swapped_length in Hi2.
          destruct (decide (i = ll)) as [->|Hine].
          { rewrite swapped_lookup_total_r; [|lia]. lia. }
          { rewrite swapped_lookup_total_ne; [|lia|lia]. apply Hl; lia. }
        * iPureIntro. rewrite /prefix_parted_r. apply Forall_drop_take_total.
          intros i Hi1 Hi2 Hi3. rewrite swapped_length in Hi3.
          destruct (decide (i = next)) as [->|Hine].
          { rewrite swapped_lookup_total_l; [|lia]. apply Hr; lia. }
          { rewrite swapped_lookup_total_ne; [|lia|lia]. apply Hr; lia. }
      + (* B !!! next > pv : it stays where it is *)
        do 2 wp_pure.
        replace (Z.of_nat next + 1)%Z with (Z.of_nat (S next)) by lia.
        iApply ("IH" $! (S next) ll B with "[] [] [] [] [] [] [] [] Harr Hlref").
        * done.
        * done.
        * done.
        * iPureIntro. lia.
        * iPureIntro. lia.
        * done.
        * iPureIntro. rewrite /prefix_parted_l. by apply Forall_take_total.
        * iPureIntro. rewrite /prefix_parted_r. apply Forall_drop_take_total.
          intros i Hi1 Hi2 Hi3.
          destruct (decide (i = next)) as [->|Hine]; [lia|apply Hr; lia].
  Qed.

  (** [in_place_pivot] partitions [A] around the value at index [pivot].  The
      returned index [len_left] is the final position of the pivot value in the
      resulting array [R]. *)
  Lemma in_place_pivot_spec (A : list nat) arr (pivot : nat) :
    ⊢ ⌜(pivot < length A)%nat⌝ -∗
      (arr ↦∗ (refl_values A)) -∗
      WP (in_place_pivot #arr #(length A) #pivot)
        {{λ len_left_v, ∃ R (len_left : nat),
              arr ↦∗ (refl_values R) ∗
              ⌜len_left_v = #len_left⌝ ∗
              ⌜R ≡ₚ A⌝ ∗
              ⌜(len_left < length R)%nat⌝ ∗
              ⌜R !!! len_left = A !!! pivot⌝ ∗
              ⌜pivot_correct R len_left len_left⌝ }}.
  Proof.
    iIntros "%Hpivot Harr". rewrite /in_place_pivot. wp_pures.
    replace (Z.of_nat (length A) - 1)%Z with (Z.of_nat (length A - 1)) by lia.
    (* move the pivot value to the last slot *)
    wp_apply (swap_spec with "[$Harr]").
    { rewrite refl_values_length. iPureIntro; split; lia. }
    iIntros (?) "Harr". rewrite refl_values_swapped; [|lia|lia].
    wp_pures.
    replace (Z.of_nat (length A) - 1)%Z with (Z.of_nat (length A - 1)) by lia.
    set (A0 := swapped pivot (length A - 1) A).
    assert (HA0len : length A0 = length A) by apply swapped_length.
    assert (HA0perm : A0 ≡ₚ A) by (apply swapped_perm; lia).
    assert (HA0piv : A0 !!! (length A - 1) = A !!! pivot)
      by (apply swapped_lookup_total_r; lia).
    (* read the pivot value *)
    wp_apply (wp_load_offset with "Harr").
    { apply list_lookup_lookup_total_lt. rewrite refl_values_length. lia. }
    iIntros "Harr". rewrite refl_values_lookup_total; last lia.
    wp_pures.
    wp_alloc lref as "Hlref".
    do 3 wp_pure.
    (* the partitioning loop *)
    wp_bind ((rec: _ _ := _)%V _)%E.
    iApply pgl_wp_mono; last first.
    { iApply (in_place_pivot_loop_spec arr lref (length A) (A0 !!! (length A - 1)%nat) A0
               $! 0%nat 0%nat A0 with "[] [] [] [] [] [] [] [] Harr Hlref").
      - iPureIntro. lia.
      - iPureIntro. lia.
      - iPureIntro. reflexivity.
      - iPureIntro. lia.
      - iPureIntro. lia.
      - iPureIntro. reflexivity.
      - iPureIntro. rewrite /prefix_parted_l take_0 //.
      - iPureIntro. rewrite /prefix_parted_r take_0 drop_nil //. }
    iIntros (?) "H".
    iDestruct "H" as (B ll) "(Harr & Hlref & %HBlen & %HBperm & %Hll & %HBpv & %Hl & %Hr)".
    rewrite /prefix_parted_l in Hl. rewrite /prefix_parted_r in Hr.
    pose proof (proj1 (Forall_take_total
                         (fun v => (v <= A0 !!! (length A - 1))%nat) ll B) Hl) as Hl'.
    pose proof (proj1 (Forall_drop_take_total
                         (fun v => (v > A0 !!! (length A - 1))%nat) ll (length A - 1) B) Hr)
      as Hr'.
    clear Hl Hr. rename Hl' into Hl. rename Hr' into Hr.
    wp_pures.
    wp_load.
    wp_pures.
    replace (Z.of_nat (length A) - 1)%Z with (Z.of_nat (length A - 1)) by lia.
    (* move the pivot value back to its final position *)
    wp_apply (swap_spec with "[$Harr]").
    { rewrite refl_values_length. iPureIntro; split; lia. }
    iIntros (?) "Harr". rewrite refl_values_swapped; [|lia|lia].
    wp_pures.
    wp_load.
    iModIntro.
    iExists (swapped ll (length A - 1) B), ll.
    iFrame.
    assert (Hfinal : swapped ll (length A - 1) B !!! ll = A !!! pivot).
    { rewrite swapped_lookup_total_l; [|lia]. by rewrite HBpv. }
    iPureIntro. repeat split.
    - rewrite swapped_perm; [|lia|lia]. by rewrite HBperm.
    - rewrite swapped_length. lia.
    - exact Hfinal.
    - rewrite /prefix_parted_l Hfinal -HA0piv. apply Forall_take_total.
      intros i Hi1 Hi2. rewrite swapped_length in Hi2.
      rewrite swapped_lookup_total_ne; [|lia|lia]. apply Hl; lia.
    - rewrite /prefix_parted_r Hfinal -HA0piv. apply Forall_drop_take_total.
      intros i Hi1 Hi2 Hi3. rewrite swapped_length in Hi2, Hi3.
      destruct (decide (i = length A - 1)%nat) as [->|Hine].
      + rewrite swapped_lookup_total_r; [|lia]. apply Hr; lia.
      + rewrite swapped_lookup_total_ne; [|lia|lia]. apply Hr; lia.
  Qed.


  Definition quicksort :=
    (rec: "quicksort" "arr" "len" :=
       if: ("len" = #0)%E
        then #()
        else
          let: "pivot" := rand "len" in
          let: "len_left" := in_place_pivot "arr" "len" "pivot" in
          let: "left" := "arr" in
          let: "right" := (#1 + "len_left") in
          let: "len_right" := ("len" - "right" + #1) in
          "quicksort" "left" "len_left" ;;
          "quicksort" "right" "len_right")%V.

  Lemma quicksort_spec arr (A : list nat) :
    ⊢ {{{ (arr ↦∗ (refl_values A)) }}}
        quicksort #arr #(length A)
      {{{ v, RET v; ∃ A1, ((arr ↦∗ refl_values A1 ∗ ⌜(sorted A1)⌝))}}}.
  (* NOT PROVEN.  The previous (already admit-riddled) proof script was written
     against the earlier, unsound statement of [in_place_pivot_spec]; it no
     longer applies now that the spec requires [pivot < length A] and exposes
     the position of the pivot in the result.  Note also that [quicksort]
     samples the pivot with [rand "len"], i.e. uniformly in [0, len], so the
     pivot index can be out of bounds -- the program itself still needs an
     off-by-one fix ([rand ("len" - #1)]) before this can be proven. *)
  Proof. Admitted.


End in_place_quicksort.
