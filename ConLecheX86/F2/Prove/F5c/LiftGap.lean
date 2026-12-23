import ConLecheX86.F2.Prove.F5c.LiftFacts
import ConLecheX86.Prove.F5c.LiftGap
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.F5c.LiftNV
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtPut
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F5c.CtAt
open ConLecheX86.F2.Prove.Kept.Fresh (NameOK)
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView wT)
open ConLecheX86.Prove.F5c.Lift.Facts (sigmaC sigmaC_meets node_of_decodeN namesDec_of_mem entry_of_node
  NamesOK.res)

namespace ConLecheX86.F2.Prove.F5c.Lift.Facts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.Lift

variable [XHost]

/-! ## `NameOK` at a boundary view -/

omit [XHost] in
/-- **At a boundary view `NameOK` is `EnvRep`'s** (its `word` and `off_len`). -/
theorem nameOK_of_rep {st : Store} {fe : EnvV} {img : StoreImg2} {e : Env.EnvImg} (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e)
    (hb : fe.ovl = []) : NameOK st fe img.us := by
  intro n hn
  obtain ⟨v, hv⟩ := node_of_decodeN hn
  obtain ⟨hw0, hwk⟩ := hr.word n v hv
  have hfind : fe.findV st n = fe.base.findH st n := by simp [EnvV.findV, hb]
  have hnw : (u64At img.us (n + 4)).toNat % 2 ^ 32 = ConLecheX86.F2.Prove.Env.nw img.us n := by
    simp [ConLecheX86.F2.Prove.Env.nw, ConLecheX86.Prove.Store.fld]
  rw [hfind, hnw]
  unfold EnvT.findH
  cases hd : st.declOf n with
  | zero =>
    simp only [Option.isSome_none, Bool.false_eq_true, iff_false, Decidable.not_not]
    exact hw0.mp hd
  | succ k =>
    have ho := hwk k hd
    have hk : k < fe.base.consts.size := by
      rw [← hr.off_len]; exact (List.getElem?_eq_some_iff.mp ho).1
    simp only [Array.getElem?_eq_getElem hk, Option.isSome_some, iff_true]
    intro h0
    have := hw0.mpr h0
    omega

omit [XHost] in
/-- **The overlay word `kr_fresh` reads** (`S_OVL_N` = the overlay's length, at most `COVL`): 0 iff no overlay. -/
theorem ovl_iff {st : Store} {fe : EnvV} {img : StoreImg2} {e : Env.EnvImg} (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e) :
    BitVec.ofNat 64 e.n = 0#64 ↔ fe.ovl = [] := by
  have h1 : fe.ovl.length = e.n := hr.ovl_len
  have h2 : e.n ≤ 1048576 := hr.n_le
  constructor
  · intro h
    have h3 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h3
    exact List.eq_nil_of_length_eq_zero (by omega)
  · intro h
    have h0 : e.n = 0 := by rw [← h1, h]; rfl
    rw [h0]

omit [XHost] in
/-- **The environment part after the put** (the R set changed, the arena's words a `WStep`: `kr_fresh`'s header
bits and the half write of word `k + 3`). Not a `StoreStep` (old words change), so not `EnvOKW.of_step`; one
named field per part, so that a further field breaks only this lemma. -/
theorem envOKW_put {fe : EnvV} {st : Store} {img img' : StoreImg2} {e : Env.EnvImg} (h : EnvOKW fe st img e)
    (hwf : st.WF2) {k : Nat} (hs : WStep st k img.us img'.us) (r : HSet) :
    EnvOKW fe { st with res := r } img' e := by
  have hx : st.Ext { st with res := r } := ⟨fun _ _ he => he, Nat.le_refl _, rfl⟩
  exact {
    rep := ConLecheX86.F2.Prove.F5c.Lift.Facts.EnvRep.step h.rep hs r
    names := NamesOK.res h.names r
    types := h.types.of_step hx rfl
    tctors := h.tctors.of_step hx rfl
    lives := h.lives.of_step hx rfl
    tbodies := h.tbodies.of_step hx rfl
    decs := h.decs.of_step hx rfl
    flags := h.flags.of_words h.wkN hx (fun _ v hv => hs.w2 hv (units_n v))
      (fun _ _ hn hn0 => by have h' := hn.symm.trans hn0; cases h')
    wkN := h.wkN.ext hx
    envDec := h.envDec.of_step hx
    decls := ConLecheX86.F2.Prove.Store.DeclWordOK.of_words h.decls hwf (fun g hg => h.rep.decl_name g hg) hx rfl
      (fun _ v hv => hs.w2 hv (units_n v))
      (fun _ _ hn hn0 => by have h' := hn.symm.trans hn0; cases h')
    flagsX := h.flagsX.of_words h.wkN hx (fun _ v hv => hs.w2 hv (units_n v))
      (fun _ _ hn hn0 => by have h' := hn.symm.trans hn0; cases h')
    ovlDec := h.ovlDec.of_ext hx }

omit [XHost] in
/-- The second cache word of a const node lies in the arena (record word `k + 3` = units `k + 6`, `k + 7`). -/
theorem k3_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {k : Nat} {n us : Handle}
    (hk : st.node? k = some (.e (.const n us))) : k + 7 < img.us.length := by
  obtain ⟨ek, hek, hekn⟩ := entry_of_node hk
  have h1 := (hok.wf2.span k ek hek).2
  have h2 := hok.wf2.top_le
  have h3 := hok.arena.len
  rw [hekn, units_const] at h1
  simp only [Handle] at h1
  omega

/-! ## The memory -/

/-- The native's ghost at a knot entry, at the view `NV.tv P` (`P` = the family's member at the entry's T image:
`wTg i0`, `dwT (wTg i0)`). -/
def ghost {V : ConLecheX86.F2.Prove.F7.KView} (P : Store → StoreImg2 → StoreTImg → Prop) (a : ConLecheX86.F2.Prove.F7.KArgs V CK) (img : StoreImg2) (tv : StoreTImg)
    (e : Env.EnvImg) (kp : ConLecheX86.F2.Prove.View.KeptW) (n us : Handle) : CtArgs (ConLecheX86.F2.Prove.F5c.Lift.NV.tv P) :=
  ⟨a.σ.store, img, tv, a.fe, e, a.φ, kp.lr, kp.walk, kp.wb, kp.gen, a.lim, a.lo, a.a.k, n, us⟩

end ConLecheX86.F2.Prove.F5c.Lift.Facts
