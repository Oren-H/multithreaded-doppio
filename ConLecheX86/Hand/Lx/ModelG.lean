import ConLecheX86.F2.Prove.F5c.LPModelG
import ConLecheX86.Hand.Lx.ModelT
import ConLecheX86.Hand.Lx.Contracts

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (LvOK lvOK_ext)
open ConLecheX86.F2.Prove.F5c

namespace ConLecheX86.Hand.Lx

/-- A handle does not decode both as an expression and as a level list. -/
theorem decodeE_decodeLs_false {st : Store} {h : Handle} (he : (st.decodeE h).isSome)
    (hl : (st.decodeLs h).isSome) : False := by
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome he
  have hu : ∃ us, st.viewLs? h = some us := by
    unfold Store.decodeLs at hl
    split at hl
    · exact ⟨_, ‹_›⟩
    · cases hl
  obtain ⟨us, hu⟩ := hu
  unfold Store.viewE? at hv
  unfold Store.viewLs? at hu
  split at hv <;> split at hu <;> simp_all

/-- A handle does not decode both as a level and as an expression, or both as a level and as a level list. -/
theorem decodeL_false {st : Store} {h : Handle} (hl : (st.decodeL h).isSome) (ho : (st.decodeE h).isSome ∨ (st.decodeLs h).isSome) : False := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hl
  have hu : ∃ v, st.viewL? h = some v := by have := decodeL_inv hU; cases U with
    | zero => exact ⟨_, this⟩
    | succ _ => obtain ⟨_, hv, -⟩ := this; exact ⟨_, hv⟩
    | max _ _ => obtain ⟨_, _, hv, -⟩ := this; exact ⟨_, hv⟩
    | imax _ _ => obtain ⟨_, _, hv, -⟩ := this; exact ⟨_, hv⟩
    | param _ => obtain ⟨_, hv, -⟩ := this; exact ⟨_, hv⟩
  obtain ⟨v, hu⟩ := hu
  unfold Store.viewL? at hu
  rcases ho with he | he
  · obtain ⟨w, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome he
    unfold Store.viewE? at hv
    split at hv <;> split at hu <;> simp_all
  · obtain ⟨us, hv, -⟩ := ConLecheX86.Prove.F5c.lp_ls_kids he
    unfold Store.viewLs? at hv
    split at hv <;> split at hu <;> simp_all

theorem isSome_decodeL_extX {st st' : Store} (hx : Ext st st') {h : Handle} (hl : (st.decodeL h).isSome) : (st'.decodeL h).isSome :=
  ConLecheX86.Prove.F5c.isSomeL_ext hx hl

theorem isSome_decodeLs_extX {st st' : Store} (hx : Ext st st') {h : Handle} (hl : (st.decodeLs h).isSome) :
    (st'.decodeLs h).isSome := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hl
  rw [ConLecheX86.Link.decodeLs_ext hx hn]; rfl

theorem EntDec.ext {st st' : Store} {e : LxE} (h : EntDec st e) (hx : Ext st st') : EntDec st' e := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨isSome_decodeE_ext hx a, isSome_decodeE_ext hx b⟩
  · exact Or.inr (Or.inl ⟨isSome_decodeLs_extX hx a, isSome_decodeLs_extX hx b⟩)
  · exact Or.inr (Or.inr ⟨isSome_decodeL_extX hx a, isSome_decodeL_extX hx b⟩)

theorem LxDec.extM {st st' : Store} {lx : Nat → Option LxE} (h : LxDec st lx) (hx : Ext st st') :
    LxDec st' lx :=
  fun j e he => (h j e he).ext hx

variable {sl : Handle → Nat} {k : LxKey} {ks us : List Handle}

/-- A probe's hit is an entry with the probed key. -/
theorem lxHit_ent {lx : Nat → Option LxE} {h r : Handle} (hh : lxHit sl k lx h = some r) :
    ∃ e, lx (sl h) = some e ∧ e.h = h ∧ e.r = r := by
  unfold lxHit at hh
  split at hh
  · rename_i e he
    split at hh
    · rename_i hc
      cases hh
      exact ⟨e, he, hc.1, rfl⟩
    · cases hh
  · cases hh

/-- A hit at an expression answers an expression. -/
theorem lxHit_decE {st : Store} {lx : Nat → Option LxE} {h r : Handle} (ht : LxDec st lx)
    (hh : lxHit sl k lx h = some r) (hd : (st.decodeE h).isSome) : (st.decodeE r).isSome := by
  obtain ⟨e, he, rfl, rfl⟩ := lxHit_ent hh
  rcases ht _ e he with ⟨-, b⟩ | ⟨a, -⟩ | ⟨a, -⟩
  · exact b
  · exact (decodeE_decodeLs_false hd a).elim
  · exact (decodeL_false a (Or.inl hd)).elim

/-- A hit at a level list answers a level list. -/
theorem lxHit_decLs {st : Store} {lx : Nat → Option LxE} {h r : Handle} (ht : LxDec st lx)
    (hh : lxHit sl k lx h = some r) (hd : (st.decodeLs h).isSome) : (st.decodeLs r).isSome := by
  obtain ⟨e, he, rfl, rfl⟩ := lxHit_ent hh
  rcases ht _ e he with ⟨a, -⟩ | ⟨-, b⟩ | ⟨a, -⟩
  · exact (decodeE_decodeLs_false a hd).elim
  · exact b
  · exact (decodeL_false a (Or.inr hd)).elim

/-- A hit at a level answers a level. -/
theorem lxHit_decL {st : Store} {lx : Nat → Option LxE} {h r : Handle} (ht : LxDec st lx)
    (hh : lxHit sl k lx h = some r) (hd : (st.decodeL h).isSome) : (st.decodeL r).isSome := by
  obtain ⟨e, he, rfl, rfl⟩ := lxHit_ent hh
  rcases ht _ e he with ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, b⟩
  · exact (decodeL_false hd (Or.inl a)).elim
  · exact (decodeL_false hd (Or.inr a)).elim
  · exact b

/-- The write keeps LX's answers decoding when the written entry does. -/
theorem LxDec.put {st : Store} {lx : Nat → Option LxE} {h r : Handle} (ht : LxDec st lx)
    (he : EntDec st ⟨h, k.us, k.n, k.ks, r, k.pa⟩) : LxDec st (lxPut sl k lx h r) := by
  intro j e hj
  unfold lxPut at hj
  split at hj
  · cases hj; exact he
  · exact ht j e hj

/-- The arm's end, inverted. -/
theorem gxOut_inv {h r : Handle} {o : Option (Handle × ILPX)} {s' : ILPX} (he : gxOut sl k h o = some (r, s')) :
    ∃ s2, o = some (r, s2) ∧ s' = { s2 with lx := lxPut sl k s2.lx h r } := by
  cases o with
  | none => cases he
  | some p =>
    obtain ⟨r2, s2⟩ := p
    simp only [gxOut, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨s2, rfl, rfl⟩

/-- The arm's intern and write, after the children: what the walk leaves. -/
theorem gx_fin {s s2 s3 : ILPX} {v : NodeE} {r h : Handle} (hx : Ext s.st s2.st) (hwf : s2.st.WF2)
    (ht : LxDec s2.st s2.lx) (hi : internX s2 v = some (r, s3)) (hk : s2.st.KidsOK (.e v))
    (hd : (s.st.decodeE h).isSome) :
    s3.st.WF2 ∧ Ext s.st s3.st ∧ (s3.st.decodeE r).isSome ∧
      LxDec s3.st (lxPut sl k s3.lx h r) := by
  obtain ⟨hi', hlx⟩ := internX_inv hi
  obtain ⟨w, x, hn, -⟩ := ConLecheX86.Link.intern2_spec_WF2 (v := .e v) hwf hk hi'
  have hdr : (s3.st.decodeE r).isSome := decodeE_isSome_view w.toWF (viewE_of_nodeE hn)
  have ht3 : LxDec s3.st s3.lx := by rw [hlx]; exact ht.extM x
  exact ⟨w, hx.trans x, hdr, ht3.put (Or.inl ⟨isSome_decodeE_ext (hx.trans x) hd, hdr⟩)⟩

/-- One level of the list keeps `WF2`, grows the store, answers a level, keeps LX's answers decoding. -/
theorem lvX_grows {u r : Handle} {s s' : ILPX} (hwf : s.st.WF2) (hl : LvOK ks us s.st = true) (hd : (s.st.decodeL u).isSome) (ht : LxDec s.st s.lx)
    (hrun : lvX sl k ks us u s = some (r, s')) : s'.st.WF2 ∧ Ext s.st s'.st ∧ (s'.st.decodeL r).isSome ∧ LxDec s'.st s'.lx := by
  rcases lvX_inv hrun with ⟨-, h1, e⟩ | ⟨-, hh, rfl⟩ | ⟨-, -, h1, e⟩
  · obtain ⟨w, x, d⟩ := substLW_grows u s.st r s'.st hwf hl hd h1
    exact ⟨w, x, d, by rw [e]; exact ht.extM x⟩
  · exact ⟨hwf, Ext.refl _, lxHit_decL ht hh hd, ht⟩
  · obtain ⟨w, x, d⟩ := substLW_grows u s.st r s'.st hwf hl hd h1
    exact ⟨w, x, d, by rw [e]; exact (ht.extM x).put (Or.inr (Or.inr ⟨isSome_decodeL_extX x hd, d⟩))⟩

/-- The list's levels, the same. -/
theorem lvsX_grows : ∀ {hs rs : List Handle} {s s' : ILPX}, s.st.WF2 → LvOK ks us s.st = true → (∀ v ∈ hs, (s.st.decodeL v).isSome) → LxDec s.st s.lx →
    lvsX sl k ks us hs s = some (rs, s') → s'.st.WF2 ∧ Ext s.st s'.st ∧ (∀ v ∈ rs, (s'.st.decodeL v).isSome) ∧ LxDec s'.st s'.lx
  | [], rs, s, s', hwf, _, _, ht, h => by cases h; exact ⟨hwf, Ext.refl _, fun _ hv => (List.not_mem_nil hv).elim, ht⟩
  | u :: hs, rs, s, s', hwf, hl, hd, ht, h => by
    obtain ⟨r, s1, rs', h1, h2, rfl⟩ := lvsX_cons_inv h
    obtain ⟨w1, x1, d1, t1⟩ := lvX_grows hwf hl (hd u (by simp)) ht h1
    obtain ⟨w2, x2, d2, t2⟩ := lvsX_grows w1 (lvOK_ext x1 hl) (fun v hv => isSome_decodeL_extX x1 (hd v (by simp [hv]))) t1 h2
    refine ⟨w2, x1.trans x2, fun v hv => ?_, t2⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact isSome_decodeL_extX x2 d1
    · exact d2 v hv

/-- The `const` arm's list keeps `WF2`, grows the store, answers a level list, keeps LX's answers decoding. -/
theorem lsNodeX_grows {vs r : Handle} {s s' : ILPX} (hwf : s.st.WF2) (hl : LvOK ks us s.st = true)
    (hd : (s.st.decodeLs vs).isSome) (ht : LxDec s.st s.lx) (hrun : lsNodeX sl k ks us vs s = some (r, s')) :
    s'.st.WF2 ∧ Ext s.st s'.st ∧ (s'.st.decodeLs r).isSome ∧ LxDec s'.st s'.lx := by
  by_cases hc : s.st.hasLP vs = true
  · have hrun' := hrun
    unfold lsNodeX at hrun'
    simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false] at hrun'
    cases hh : lxHit sl k s.lx vs with
    | some r0 =>
      simp only [hh, Option.some.injEq, Prod.mk.injEq] at hrun'
      obtain ⟨rfl, rfl⟩ := hrun'
      exact ⟨hwf, Ext.refl _, lxHit_decLs ht hh hd, ht⟩
    | none =>
      simp only [hh] at hrun'
      cases hv : s.st.viewLs? vs with
      | none => simp only [hv, reduceCtorEq] at hrun'
      | some hs =>
        simp only [hv] at hrun'
        cases h1 : lvsX sl k ks us hs s with
        | none => simp only [h1, reduceCtorEq] at hrun'
        | some p =>
          obtain ⟨hs', s1⟩ := p
          simp only [h1] at hrun'
          cases h2 : s1.st.internLsC2 hs' with
          | none => simp only [h2, reduceCtorEq] at hrun'
          | some q =>
            obtain ⟨g, st2⟩ := q
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at hrun'
            obtain ⟨rfl, rfl⟩ := hrun'
            obtain ⟨hs0, hv0, hall⟩ := ConLecheX86.Prove.F5c.lp_ls_kids hd
            rw [hv] at hv0; cases hv0
            obtain ⟨w1, x1, d1, t1⟩ := lvsX_grows hwf hl hall ht h1
            have hL : (s1.st.decodeLList hs').isSome := by rw [decodeLList_isSome]; exact List.all_eq_true.mpr d1
            obtain ⟨L, hL'⟩ := Option.isSome_iff_exists.mp hL
            obtain ⟨w2, x2, d2⟩ := internLsC2_spec_WF2 w1 hL' h2
            have d2' : (st2.decodeLs g).isSome := by rw [d2]; rfl
            exact ⟨w2, x1.trans x2, d2', (t1.extM x2).put (Or.inr (Or.inl ⟨isSome_decodeLs_extX (x1.trans x2) hd, d2'⟩))⟩
  · have hc' : s.st.hasLP vs = false := by simpa using hc
    rw [lsx_cut hc'] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hwf, Ext.refl _, hd, ht⟩

/-- **The walk keeps `WF2`, grows the store, its answer decodes, LX's answers decode.** -/
theorem gxGo_grows : ∀ (h : Handle) (s : ILPX) (r : Handle) (s' : ILPX),
    s.st.WF2 → LvOK ks us s.st = true → (s.st.decodeE h).isSome → LxDec s.st s.lx →
    gxGo sl k ks us h s = some (r, s') →
    s'.st.WF2 ∧ Ext s.st s'.st ∧ (s'.st.decodeE r).isSome ∧ LxDec s'.st s'.lx := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (s : ILPX) (r : Handle) (s' : ILPX),
      s.st.WF2 → LvOK ks us s.st = true → (s.st.decodeE x).isSome → LxDec s.st s.lx →
      gxEnter sl k ks us x s = some (r, s') →
      s'.st.WF2 ∧ Ext s.st s'.st ∧ (s'.st.decodeE r).isSome ∧ LxDec s'.st s'.lx := by
    intro x hx s r s' hwf hl hd ht hrun
    rw [gxEnter.eq_def] at hrun
    split at hrun
    · cases hrun; exact ⟨hwf, Ext.refl _, hd, ht⟩
    · exact ih x hx s r s' hwf hl hd ht hrun
  intro s r s' hwf hl hd ht hrun
  rw [gxGo.eq_def] at hrun
  split at hrun
  · rename_i r0 hh
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hwf, Ext.refl _, lxHit_decE ht hh hd, ht⟩
  · obtain ⟨v, hv⟩ := view_of_isSome hd
    rw [hv] at hrun
    cases v with
    | bvar _ => cases hrun; exact ⟨hwf, Ext.refl _, hd, ht⟩
    | natLit _ => cases hrun; exact ⟨hwf, Ext.refl _, hd, ht⟩
    | strLit _ => cases hrun; exact ⟨hwf, Ext.refl _, hd, ht⟩
    | sort u =>
      have ku := ConLecheX86.Prove.F5c.lp_kids_sort hwf.toWF hv
      simp only at hrun
      obtain ⟨s2, ho, rfl⟩ := gxOut_inv hrun
      split at ho
      · cases ho
      · rename_i u' st₁ h1
        obtain ⟨w1, x1, d1⟩ := substLW_grows u s.st u' st₁ hwf hl ku h1
        exact gx_fin (s2 := { s with st := st₁ }) x1 w1 (ht.extM x1) ho d1 hd
    | const n vs =>
      obtain ⟨kn, kvs⟩ := ConLecheX86.Prove.F5c.lp_kids_const hwf.toWF hv
      simp only at hrun
      obtain ⟨s2, ho, rfl⟩ := gxOut_inv hrun
      split at ho
      · cases ho
      · rename_i vs' s1 h1
        obtain ⟨w1, x1, d1, t1⟩ := lsNodeX_grows hwf hl kvs ht h1
        exact gx_fin x1 w1 t1 ho ⟨isSomeN_ext x1 kn, d1⟩ hd
    | fvar idx ty =>
      have kt := ConLecheX86.Prove.F5c.lp_kids_fvar hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i hty
        obtain ⟨s2, ho, rfl⟩ := gxOut_inv hrun
        cases h1 : gxEnter sl k ks us ty s with
        | none => rw [h1] at ho; cases ho
        | some p1 =>
          obtain ⟨ty', s1⟩ := p1
          rw [h1] at ho
          simp only at ho
          split at ho
          case isFalse => cases ho
          rename_i hix
          obtain ⟨w1, x1, d1, t1⟩ := henter ty hty s ty' s1 hwf hl kt ht h1
          exact gx_fin x1 w1 t1 ho d1 hd
      · cases hrun
    | app f a =>
      obtain ⟨kf, ka⟩ := kids_app hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i hf
        split at hrun
        · rename_i ha
          obtain ⟨s3, ho, rfl⟩ := gxOut_inv hrun
          cases h1 : gxEnter sl k ks us f s with
          | none => rw [h1] at ho; cases ho
          | some p1 =>
            obtain ⟨f', s1⟩ := p1
            rw [h1] at ho
            simp only at ho
            obtain ⟨w1, x1, d1, t1⟩ := henter f hf s f' s1 hwf hl kf ht h1
            cases h2 : gxEnter sl k ks us a s1 with
            | none => rw [h2] at ho; cases ho
            | some p2 =>
              obtain ⟨a', s2⟩ := p2
              rw [h2] at ho
              simp only at ho
              obtain ⟨w2, x2, d2, t2⟩ := henter a ha s1 a' s2 w1 (lvOK_ext x1 hl) (isSome_ext x1 ka) t1 h2
              exact gx_fin (x1.trans x2) w2 t2 ho ⟨isSome_ext x2 d1, d2⟩ hd
        · cases hrun
      · cases hrun
    | lam t b =>
      obtain ⟨kt, kb⟩ := kids_lam hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i htt
        split at hrun
        · rename_i hb
          obtain ⟨s3, ho, rfl⟩ := gxOut_inv hrun
          cases h1 : gxEnter sl k ks us t s with
          | none => rw [h1] at ho; cases ho
          | some p1 =>
            obtain ⟨t', s1⟩ := p1
            rw [h1] at ho
            simp only at ho
            obtain ⟨w1, x1, d1, t1⟩ := henter t htt s t' s1 hwf hl kt ht h1
            cases h2 : gxEnter sl k ks us b s1 with
            | none => rw [h2] at ho; cases ho
            | some p2 =>
              obtain ⟨b', s2⟩ := p2
              rw [h2] at ho
              simp only at ho
              obtain ⟨w2, x2, d2, t2⟩ := henter b hb s1 b' s2 w1 (lvOK_ext x1 hl) (isSome_ext x1 kb) t1 h2
              exact gx_fin (x1.trans x2) w2 t2 ho ⟨isSome_ext x2 d1, d2⟩ hd
        · cases hrun
      · cases hrun
    | forallE t b =>
      obtain ⟨kt, kb⟩ := kids_forallE hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i htt
        split at hrun
        · rename_i hb
          obtain ⟨s3, ho, rfl⟩ := gxOut_inv hrun
          cases h1 : gxEnter sl k ks us t s with
          | none => rw [h1] at ho; cases ho
          | some p1 =>
            obtain ⟨t', s1⟩ := p1
            rw [h1] at ho
            simp only at ho
            obtain ⟨w1, x1, d1, t1⟩ := henter t htt s t' s1 hwf hl kt ht h1
            cases h2 : gxEnter sl k ks us b s1 with
            | none => rw [h2] at ho; cases ho
            | some p2 =>
              obtain ⟨b', s2⟩ := p2
              rw [h2] at ho
              simp only at ho
              obtain ⟨w2, x2, d2, t2⟩ := henter b hb s1 b' s2 w1 (lvOK_ext x1 hl) (isSome_ext x1 kb) t1 h2
              exact gx_fin (x1.trans x2) w2 t2 ho ⟨isSome_ext x2 d1, d2⟩ hd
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
            obtain ⟨s4, ho, rfl⟩ := gxOut_inv hrun
            cases h1 : gxEnter sl k ks us t s with
            | none => rw [h1] at ho; cases ho
            | some p1 =>
              obtain ⟨t', s1⟩ := p1
              rw [h1] at ho
              simp only at ho
              obtain ⟨w1, x1, d1, t1⟩ := henter t htt s t' s1 hwf hl kt ht h1
              cases h2 : gxEnter sl k ks us x s1 with
              | none => rw [h2] at ho; cases ho
              | some p2 =>
                obtain ⟨x', s2⟩ := p2
                rw [h2] at ho
                simp only at ho
                obtain ⟨w2, x2, d2, t2⟩ := henter x hx s1 x' s2 w1 (lvOK_ext x1 hl) (isSome_ext x1 kx) t1 h2
                cases h3 : gxEnter sl k ks us b s2 with
                | none => rw [h3] at ho; cases ho
                | some p3 =>
                  obtain ⟨b', s3⟩ := p3
                  rw [h3] at ho
                  simp only at ho
                  obtain ⟨w3, x3, d3, t3⟩ := henter b hb s2 b' s3 w2 (lvOK_ext (x1.trans x2) hl)
                    (isSome_ext (x1.trans x2) kb) t2 h3
                  exact gx_fin ((x1.trans x2).trans x3) w3 t3 ho
                    ⟨isSome_ext (x2.trans x3) d1, isSome_ext x3 d2, d3⟩ hd
          · cases hrun
        · cases hrun
      · cases hrun
    | proj sn i e =>
      obtain ⟨kn, ke⟩ := kids_proj hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i he
        obtain ⟨s2, ho, rfl⟩ := gxOut_inv hrun
        cases h1 : gxEnter sl k ks us e s with
        | none => rw [h1] at ho; cases ho
        | some p1 =>
          obtain ⟨e', s1⟩ := p1
          rw [h1] at ho
          simp only at ho
          obtain ⟨w1, x1, d1, t1⟩ := henter e he s e' s1 hwf hl ke ht h1
          exact gx_fin x1 w1 t1 ho ⟨isSomeN_ext x1 kn, d1⟩ hd
      · cases hrun

end ConLecheX86.Hand.Lx
