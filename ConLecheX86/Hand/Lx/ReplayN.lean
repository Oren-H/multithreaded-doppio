import ConLecheX86.Hand.Lx.ReplayLN

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (LvOK lvOK_ext lp_hasLP_ext lp_ls_kids)
open ConLecheX86.F2.Prove.F5c

namespace ConLecheX86.Hand.Lx

variable {ks us : List Handle}

/-! ## Nodes kept, the top and the capacity free -/

theorem keptN_of {a b c : Store} (hx : Ext a b) (hk : NodesKept b c) : NodesKept a c :=
  fun g ent he => hk g ent (hx.nodes g ent he)

theorem node?_keptN {st st' : Store} (hx : NodesKept st st') {h : Handle} {v : Node} (hv : st.node? h = some v) :
    st'.node? h = some v := by
  unfold Store.node? at *
  cases hn : st.nodes[h]? with
  | none => rw [hn] at hv; cases hv
  | some ent => rw [hx h ent hn]; rw [hn] at hv; exact hv

theorem viewE_keptN {st st' : Store} (hx : NodesKept st st') {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    st'.viewE? h = some v := by
  unfold Store.viewE? at *
  cases hn : st.node? h with
  | none => rw [hn] at hv; cases hv
  | some w => rw [node?_keptN hx hn]; rw [hn] at hv; exact hv

/-- The `hasLP` bit of an expression that decodes is the same in every store that keeps the nodes. -/
theorem hasLP_keptN {st st' : Store} (hx : NodesKept st st') {c : Handle} (hd : (st.decodeE c).isSome) :
    st'.hasLP c = st.hasLP c := by
  obtain ⟨w, hw⟩ := view_of_isSome hd
  have hn : st.node? c = some (.e w) := node_of_viewE hw
  unfold Store.hasLP Store.hdrD Store.hdr?
  unfold Store.node? at hn
  cases he : st.nodes[c]? with
  | none => rw [he] at hn; cases hn
  | some ent => rw [hx c ent he]

/-- **A run succeeds again on every well-formed store that keeps its nodes** (the top and the capacity free), with
the same answer and the same table. -/
theorem walk_growN : ∀ (h : Handle) (s : ILPS) (r : Handle) (s1 : ILPS),
    s.st.WF2 → LvOK ks us s.st = true → LPTabDec s.st s.tab →
    instLPGoTF2 ks us h s = some (r, s1) → ∀ st2 : Store, s1.st.WF2 → st2.WF2 → NodesKept s1.st st2 →
    instLPGoTF2 ks us h { st := st2, tab := s.tab } = some (r, { st := st2, tab := s1.tab }) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (s : ILPS) (r : Handle) (s1 : ILPS),
      s.st.WF2 → LvOK ks us s.st = true → (s.st.decodeE x).isSome → LPTabDec s.st s.tab →
      instLPEnterTF2 ks us x s = some (r, s1) → ∀ st2 : Store, s1.st.WF2 → st2.WF2 → NodesKept s1.st st2 →
      instLPEnterTF2 ks us x { st := st2, tab := s.tab } = some (r, { st := st2, tab := s1.tab }) := by
    intro x hx s r s1 hwf hl hd ht hrun st2 hw1 hw2 hk
    obtain ⟨-, x1, -, -⟩ := instLPEnterTF2_grows hwf hl hd ht hrun
    have hlp : st2.hasLP x = s.st.hasLP x := hasLP_keptN (keptN_of x1 hk) hd
    cases hc : s.st.hasLP x with
    | false =>
      rw [enter_cut hc] at hrun
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact enter_cut (s := { st := st2, tab := s.tab }) (hlp.trans hc)
    | true =>
      rw [enter_go hc] at hrun
      rw [enter_go (s := { st := st2, tab := s.tab }) (hlp.trans hc)]
      exact ih x hx s r s1 hwf hl ht hrun st2 hw1 hw2 hk
  intro s r s1 hwf hl ht hrun st2 hw1 hw2 hk
  cases hh : s.hit h with
  | some r0 =>
    rw [go_hit hh] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact go_hit ((hit_st s st2 h).trans hh)
  | none =>
  have hm := (hit_st s st2 h).trans hh
  have hrun0 := hrun
  rw [instLPGoTF2.eq_def] at hrun
  simp only [hh] at hrun
  obtain ⟨-, hxs, -, -⟩ := instLPGoTF2_grows h s r s1 hwf hl (walk_dec hwf hh hrun0) ht hrun0
  have hx2 : NodesKept s.st st2 := keptN_of hxs hk
  cases hv : s.st.viewE? h with
  | none => rw [hv] at hrun; cases hrun
  | some v =>
  rw [hv] at hrun
  have hv2 := viewE_keptN hx2 hv
  cases v with
  | bvar _ => cases hrun; exact go_bvar hm hv2
  | natLit _ => cases hrun; exact go_lit hm hv2 (Or.inl ⟨_, rfl⟩)
  | strLit _ => cases hrun; exact go_lit hm hv2 (Or.inr ⟨_, rfl⟩)
  | sort u =>
    have ku := ConLecheX86.Prove.F5c.lp_kids_sort hwf.toWF hv
    simp only at hrun
    obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
    split at ho
    · cases ho
    · rename_i u' st₁ h1
      obtain ⟨w1, x1, d1⟩ := substLW_grows u s.st u' st₁ hwf hl ku h1
      obtain ⟨-, x3, -, -⟩ := lp_fin (s := { st := st₁, tab := s.tab }) (Ext.refl _) w1 (ht.ext x1) ho d1
      obtain ⟨hi', htab⟩ := internF2_inv ho
      have e1 : substLWF2 st2 ks us u = some (u', st2) :=
        substLWF2_replayN hwf ku h1 w1 hw2 (keptN_of x3 hk)
      have ei : ({ st := st2, tab := s.tab } : ILPS).internF2 (.sort u') = some (r, { st := st2, tab := s.tab }) :=
        internF2_of (internE2_replayN w1 hi' hw1 hw2 hk)
      rw [go_sort_run (s := { st := st2, tab := s.tab }) (st1 := st2) hm hv2 e1 ei, put_eq h r htab]
  | const n vs =>
    obtain ⟨kn, kvs⟩ := ConLecheX86.Prove.F5c.lp_kids_const hwf.toWF hv
    simp only at hrun
    obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
    split at ho
    · cases ho
    · rename_i vs' st₁ h1
      obtain ⟨w1, x1, d1⟩ := substLsNodeW_grows hwf hl kvs h1
      obtain ⟨-, x3, -, -⟩ := lp_fin (s := { st := st₁, tab := s.tab }) (Ext.refl _) w1 (ht.ext x1) ho
        ⟨isSomeN_ext x1 kn, d1⟩
      obtain ⟨hi', htab⟩ := internF2_inv ho
      have e1 : substLsNodeWMkF2 st2 ks us vs = some (vs', st2) :=
        substLsNodeWMkF2_replayN hwf kvs h1 w1 hw2 (keptN_of x3 hk)
      have ei : ({ st := st2, tab := s.tab } : ILPS).internF2 (.const n vs') =
          some (r, { st := st2, tab := s.tab }) :=
        internF2_of (internE2_replayN w1 hi' hw1 hw2 hk)
      rw [go_const_run (s := { st := st2, tab := s.tab }) (st1 := st2) hm hv2 e1 ei, put_eq h r htab]
  | fvar idx ty =>
    have kt := ConLecheX86.Prove.F5c.lp_kids_fvar hwf.toWF hv
    simp only at hrun
    split at hrun
    · rename_i hty
      obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
      cases h1 : instLPEnterTF2 ks us ty s with
      | none => rw [h1] at ho; cases ho
      | some p1 =>
        obtain ⟨ty', sA⟩ := p1
        rw [h1] at ho
        simp only at ho
        split at ho
        case isFalse => cases ho
        rename_i hix
        obtain ⟨w1, x1, d1, t1⟩ := instLPEnterTF2_grows hwf hl kt ht h1
        obtain ⟨-, x3, -, -⟩ := lp_fin (Ext.refl _) w1 t1 ho d1
        obtain ⟨hi', htab⟩ := internF2_inv ho
        have e1 := henter ty hty s ty' sA hwf hl kt ht h1 st2 w1 hw2 (keptN_of x3 hk)
        have ei : ({ st := st2, tab := sA.tab } : ILPS).internF2 (.fvar idx ty') =
            some (r, { st := st2, tab := sA.tab }) :=
          internF2_of (internE2_replayN w1 hi' hw1 hw2 hk)
        rw [go_fvar_run (s := { st := st2, tab := s.tab }) hm hv2 hty hix e1 ei, put_eq h r htab]
    · cases hrun
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf.toWF hv
    simp only at hrun
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        obtain ⟨s3, ho, rfl⟩ := ilpOut_inv hrun
        cases h1 : instLPEnterTF2 ks us f s with
        | none => rw [h1] at ho; cases ho
        | some p1 =>
          obtain ⟨f', sA⟩ := p1
          rw [h1] at ho
          simp only at ho
          obtain ⟨w1, x1, d1, t1⟩ := instLPEnterTF2_grows hwf hl kf ht h1
          cases h2 : instLPEnterTF2 ks us a sA with
          | none => rw [h2] at ho; cases ho
          | some p2 =>
            obtain ⟨a', sB⟩ := p2
            rw [h2] at ho
            simp only at ho
            obtain ⟨w2, x2, d2, t2⟩ := instLPEnterTF2_grows w1 (lvOK_ext x1 hl) (isSome_ext x1 ka) t1 h2
            obtain ⟨-, x3, -, -⟩ := lp_fin (Ext.refl _) w2 t2 ho ⟨isSome_ext x2 d1, d2⟩
            obtain ⟨hi', htab⟩ := internF2_inv ho
            have e1 := henter f hf s f' sA hwf hl kf ht h1 st2 w1 hw2 (keptN_of (x2.trans x3) hk)
            have e2 := henter a ha sA a' sB w1 (lvOK_ext x1 hl) (isSome_ext x1 ka) t1 h2 st2
              w2 hw2 (keptN_of x3 hk)
            have ei : ({ st := st2, tab := sB.tab } : ILPS).internF2 (.app f' a') =
                some (r, { st := st2, tab := sB.tab }) :=
              internF2_of (internE2_replayN w2 hi' hw1 hw2 hk)
            rw [go_app_run (s := { st := st2, tab := s.tab }) hm hv2 hf ha e1 e2 ei, put_eq h r htab]
      · cases hrun
    · cases hrun
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf.toWF hv
    simp only at hrun
    split at hrun
    · rename_i htt
      split at hrun
      · rename_i hb
        obtain ⟨s3, ho, rfl⟩ := ilpOut_inv hrun
        cases h1 : instLPEnterTF2 ks us t s with
        | none => rw [h1] at ho; cases ho
        | some p1 =>
          obtain ⟨t', sA⟩ := p1
          rw [h1] at ho
          simp only at ho
          obtain ⟨w1, x1, d1, t1⟩ := instLPEnterTF2_grows hwf hl kt ht h1
          cases h2 : instLPEnterTF2 ks us b sA with
          | none => rw [h2] at ho; cases ho
          | some p2 =>
            obtain ⟨b', sB⟩ := p2
            rw [h2] at ho
            simp only at ho
            obtain ⟨w2, x2, d2, t2⟩ := instLPEnterTF2_grows w1 (lvOK_ext x1 hl) (isSome_ext x1 kb) t1 h2
            obtain ⟨-, x3, -, -⟩ := lp_fin (Ext.refl _) w2 t2 ho ⟨isSome_ext x2 d1, d2⟩
            obtain ⟨hi', htab⟩ := internF2_inv ho
            have e1 := henter t htt s t' sA hwf hl kt ht h1 st2 w1 hw2 (keptN_of (x2.trans x3) hk)
            have e2 := henter b hb sA b' sB w1 (lvOK_ext x1 hl) (isSome_ext x1 kb) t1 h2 st2
              w2 hw2 (keptN_of x3 hk)
            have ei : ({ st := st2, tab := sB.tab } : ILPS).internF2 (.lam t' b') =
                some (r, { st := st2, tab := sB.tab }) :=
              internF2_of (internE2_replayN w2 hi' hw1 hw2 hk)
            rw [go_lam_run (s := { st := st2, tab := s.tab }) hm hv2 htt hb e1 e2 ei, put_eq h r htab]
      · cases hrun
    · cases hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf.toWF hv
    simp only at hrun
    split at hrun
    · rename_i htt
      split at hrun
      · rename_i hb
        obtain ⟨s3, ho, rfl⟩ := ilpOut_inv hrun
        cases h1 : instLPEnterTF2 ks us t s with
        | none => rw [h1] at ho; cases ho
        | some p1 =>
          obtain ⟨t', sA⟩ := p1
          rw [h1] at ho
          simp only at ho
          obtain ⟨w1, x1, d1, t1⟩ := instLPEnterTF2_grows hwf hl kt ht h1
          cases h2 : instLPEnterTF2 ks us b sA with
          | none => rw [h2] at ho; cases ho
          | some p2 =>
            obtain ⟨b', sB⟩ := p2
            rw [h2] at ho
            simp only at ho
            obtain ⟨w2, x2, d2, t2⟩ := instLPEnterTF2_grows w1 (lvOK_ext x1 hl) (isSome_ext x1 kb) t1 h2
            obtain ⟨-, x3, -, -⟩ := lp_fin (Ext.refl _) w2 t2 ho ⟨isSome_ext x2 d1, d2⟩
            obtain ⟨hi', htab⟩ := internF2_inv ho
            have e1 := henter t htt s t' sA hwf hl kt ht h1 st2 w1 hw2 (keptN_of (x2.trans x3) hk)
            have e2 := henter b hb sA b' sB w1 (lvOK_ext x1 hl) (isSome_ext x1 kb) t1 h2 st2
              w2 hw2 (keptN_of x3 hk)
            have ei : ({ st := st2, tab := sB.tab } : ILPS).internF2 (.forallE t' b') =
                some (r, { st := st2, tab := sB.tab }) :=
              internF2_of (internE2_replayN w2 hi' hw1 hw2 hk)
            rw [go_forallE_run (s := { st := st2, tab := s.tab }) hm hv2 htt hb e1 e2 ei, put_eq h r htab]
      · cases hrun
    · cases hrun
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf.toWF hv
    simp only at hrun
    split at hrun
    · rename_i htt
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb
          obtain ⟨s4, ho, rfl⟩ := ilpOut_inv hrun
          cases h1 : instLPEnterTF2 ks us t s with
          | none => rw [h1] at ho; cases ho
          | some p1 =>
            obtain ⟨t', sA⟩ := p1
            rw [h1] at ho
            simp only at ho
            obtain ⟨w1, x1, d1, t1⟩ := instLPEnterTF2_grows hwf hl kt ht h1
            cases h2 : instLPEnterTF2 ks us x sA with
            | none => rw [h2] at ho; cases ho
            | some p2 =>
              obtain ⟨x', sB⟩ := p2
              rw [h2] at ho
              simp only at ho
              obtain ⟨w2, x2, d2, t2⟩ := instLPEnterTF2_grows w1 (lvOK_ext x1 hl) (isSome_ext x1 kx) t1 h2
              cases h3 : instLPEnterTF2 ks us b sB with
              | none => rw [h3] at ho; cases ho
              | some p3 =>
                obtain ⟨b', sC⟩ := p3
                rw [h3] at ho
                simp only at ho
                obtain ⟨w3, x3, d3, t3⟩ := instLPEnterTF2_grows w2 (lvOK_ext (x1.trans x2) hl)
                  (isSome_ext (x1.trans x2) kb) t2 h3
                obtain ⟨-, x4, -, -⟩ := lp_fin (Ext.refl _) w3 t3 ho
                  ⟨isSome_ext (x2.trans x3) d1, isSome_ext x3 d2, d3⟩
                obtain ⟨hi', htab⟩ := internF2_inv ho
                have e1 := henter t htt s t' sA hwf hl kt ht h1 st2
                  w1 hw2 (keptN_of ((x2.trans x3).trans x4) hk)
                have e2 := henter x hx sA x' sB w1 (lvOK_ext x1 hl) (isSome_ext x1 kx) t1 h2 st2
                  w2 hw2 (keptN_of (x3.trans x4) hk)
                have e3 := henter b hb sB b' sC w2 (lvOK_ext (x1.trans x2) hl) (isSome_ext (x1.trans x2) kb) t2 h3
                  st2 w3 hw2 (keptN_of x4 hk)
                have ei : ({ st := st2, tab := sC.tab } : ILPS).internF2 (.letE t' x' b') =
                    some (r, { st := st2, tab := sC.tab }) :=
                  internF2_of (internE2_replayN w3 hi' hw1 hw2 hk)
                rw [go_letE_run (s := { st := st2, tab := s.tab }) hm hv2 htt hx hb e1 e2 e3 ei, put_eq h r htab]
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf.toWF hv
    simp only at hrun
    split at hrun
    · rename_i he
      obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
      cases h1 : instLPEnterTF2 ks us e s with
      | none => rw [h1] at ho; cases ho
      | some p1 =>
        obtain ⟨e', sA⟩ := p1
        rw [h1] at ho
        simp only at ho
        obtain ⟨w1, x1, d1, t1⟩ := instLPEnterTF2_grows hwf hl ke ht h1
        obtain ⟨-, x3, -, -⟩ := lp_fin (Ext.refl _) w1 t1 ho ⟨isSomeN_ext x1 kn, d1⟩
        obtain ⟨hi', htab⟩ := internF2_inv ho
        have e1 := henter e he s e' sA hwf hl ke ht h1 st2 w1 hw2 (keptN_of x3 hk)
        have ei : ({ st := st2, tab := sA.tab } : ILPS).internF2 (.proj sn i e') =
            some (r, { st := st2, tab := sA.tab }) :=
          internF2_of (internE2_replayN w1 hi' hw1 hw2 hk)
        rw [go_proj_run (s := { st := st2, tab := s.tab }) hm hv2 he e1 ei, put_eq h r htab]
    · cases hrun

/-- A replaying walk replays on every well-formed store that keeps the nodes (the top and the capacity free). -/
theorem replays_growN {st st2 : Store} {h r : Handle} (hl : LvOK ks us st = true) (hr : Replays ks us st h r)
    (h1 : st.WF2) (h2 : st2.WF2) (hk : NodesKept st st2) : Replays ks us st2 h r := by
  obtain ⟨t, hw⟩ := hr
  exact ⟨t, walk_growN h { st := st } r { st := st, tab := t } h1 hl (LPTabDec.empty st) hw st2 h1 h2 hk⟩

/-! ## Decodes in a store that keeps the nodes -/

/-- The store `b` with `a`'s capacity, `a`'s open variables and a top at least `a`'s: the same nodes. -/
def widenN (a b : Store) : Store := { b with top := max a.top b.top, cap := a.cap, ctx := a.ctx }

theorem keptN_lift {a b : Store} (hk : NodesKept a b) : Ext a (widenN a b) := ⟨hk, Nat.le_max_left _ _, rfl, rfl⟩

/-- With the same variables open. -/
theorem decodeE_keptN {a b : Store} (hwb : b.WF) (hk : NodesKept a b) {h : Handle} {E : Expr}
    (hd : a.decodeE h = some E) : (b.withCtx a.ctx).decodeE h = some E := by
  have h1 := decodeE_ext (keptN_lift hk) hd
  rwa [decodeE_congr (st := b.withCtx a.ctx) (st' := widenN a b) (K := fun _ => true) (ConLecheX86.Link.wf_withCtx hwb a.ctx) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ => rfl) rfl h rfl] at h1

theorem decodeL_keptN {a b : Store} (hwb : b.WF) (hk : NodesKept a b) {h : Handle} {L : Level}
    (hd : a.decodeL h = some L) : b.decodeL h = some L := by
  have h1 := decodeL_ext (keptN_lift hk) hd
  rwa [decodeL_congr (st := b) (st' := widenN a b) (K := fun _ => true) hwb (fun _ _ _ _ _ _ => rfl)
    (fun _ _ => rfl) h rfl] at h1

theorem decodeLs_keptN {a b : Store} (hwb : b.WF) (hk : NodesKept a b) {h : Handle} {Ls : List Level}
    (hd : a.decodeLs h = some Ls) : b.decodeLs h = some Ls := by
  have h1 := decodeLs_ext (keptN_lift hk) hd
  rwa [decodeLs_congr (st := b) (st' := widenN a b) (K := fun _ => true) hwb (fun _ _ _ _ _ _ => rfl)
    (fun _ _ => rfl) (h := h) rfl] at h1

theorem isSomeE_keptN {a b : Store} (hwb : b.WF) (hk : NodesKept a b) {h : Handle}
    (hd : (a.decodeE h).isSome) : (b.decodeE h).isSome := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨E', hE'⟩ := ConLecheX86.Link.decodeE_some (G := a.ctx) hwb (decodeE_keptN hwb hk hE) b.ctx
  exact Option.isSome_iff_exists.mpr ⟨E', hE'⟩

theorem isSomeL_keptN {a b : Store} (hwb : b.WF) (hk : NodesKept a b) {h : Handle}
    (hd : (a.decodeL h).isSome) : (b.decodeL h).isSome := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hd
  rw [decodeL_keptN hwb hk hL]; rfl

theorem isSomeLs_keptN {a b : Store} (hwb : b.WF) (hk : NodesKept a b) {h : Handle}
    (hd : (a.decodeLs h).isSome) : (b.decodeLs h).isSome := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hd
  rw [decodeLs_keptN hwb hk hL]; rfl

theorem lvOK_keptN {a b : Store} {ks0 vs0 : List Handle} (hwb : b.WF) (hk : NodesKept a b)
    (h : LvOK ks0 vs0 a = true) : LvOK ks0 vs0 b = true := by
  unfold LvOK at *
  rw [List.all_eq_true] at *
  intro v hv
  exact isSomeL_keptN hwb hk (h v hv)

theorem viewLs_keptN {st st' : Store} (hx : NodesKept st st') {h : Handle} {hs : List Handle}
    (hv : st.viewLs? h = some hs) : st'.viewLs? h = some hs := by
  unfold Store.viewLs? at *
  cases hn : st.node? h with
  | none => rw [hn] at hv; cases hv
  | some w => rw [node?_keptN hx hn]; rw [hn] at hv; exact hv

/-- A set `hasLP` bit is kept by a store that keeps the nodes. -/
theorem hasLP_keptN' {st st' : Store} (hx : NodesKept st st') {h : Handle} (hl : st.hasLP h = true) :
    st'.hasLP h = true := by
  have hl' : (((st.nodes[h]?).map Entry.hdr).getD ({} : Hdr)).lp = true := hl
  show (((st'.nodes[h]?).map Entry.hdr).getD ({} : Hdr)).lp = true
  cases he : st.nodes[h]? with
  | none => rw [he] at hl'; cases hl'
  | some ent => rw [he] at hl'; rw [hx _ ent he]; exact hl'


end ConLecheX86.Hand.Lx
