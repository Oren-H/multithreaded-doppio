import ConLecheX86.Hand.Prove.Lvl.LlqT
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Lvl.LvlC
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Hand.LvlAbove
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Prove.View.Laws.KeptStepL
import ConLecheX86.F2.Prove.F11.Iota.LvlEqConst
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (fuelTop)
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView)

namespace ConLecheX86.F2.Compose.Bridge

variable [XHost]

/-- **A level-list handle that decodes lies below `2^32`**: the `decodeLs` twin of `lkid_lt`, by the same
chain -- a handle that decodes names a node, a node lies below the store's top, the top below the arena's length. -/
theorem lsid_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeLs h).isSome) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := GenMk.live_of_decodeLs hd
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 : h < st.top := lt_top_of_nodes hok.wf hent
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  have h4 := hok.arena.len
  omega

omit [XHost] in
/-- A level-list handle that decodes has a list view. -/
theorem viewLs_some_of_decodeLs {st : Store} {u : Nat} (h : (st.decodeLs u).isSome) :
    ∃ l, st.viewLs? u = some l := by
  cases hn : st.viewLs? u with
  | none => exfalso; rw [Store.decodeLs, hn] at h; simp at h
  | some l => exact ⟨l, rfl⟩

omit [XHost] in
/-- The two answer codes are the same three numbers: `LvlC.ocode` and `F11.ob3`. -/
theorem ocode_eq_ob3 (o : Option Bool) :
    ConLecheX86.Prove.Lvl.LvlC.ocode o = ConLecheX86.Prove.F11.ob3 o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

theorem lvlEqListK_of_equivListK
    (T : ConLecheX86.F2.Prove.F11.TierI) {nd d : Nat} {e : Int64} (hnd : 96 ≤ nd)
    (h : (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK T.V fuelTop).Meets d e) :
    (ConLecheX86.F2.Prove.F11.lvlEqListK T nd).Meets d e := by
  refine h.refine ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨hr14, hr15, hregs, hrep, hφ, hφ', hlim, hneed⟩ := hargs
  obtain ⟨hdi, hsi, hdu, hdv⟩ := hregs
  refine ⟨{ y with a := (⟨y.a.us, y.a.vs⟩ : ConLecheX86.Prove.Lvl.Equiv.HH) }, emp, ?_, ?_, ?_, ?_,
    fun _ _ => trivial, fun _ _ he => he⟩
  ·
    show (ConLecheX86.F2.Prove.F7.rmC T.V _ _ _).pre y t.noMem ⊢ _
    simp only [ConLecheX86.F2.Prove.F7.rmC, sepConj_emp]
    exact fun _ hm => hm
  ·
    replace hneed : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
    refine ⟨hr14, hr15, ⟨hdi, hsi, lsid_lt hrep.1 hdu, lsid_lt hrep.1 hdv, hdu, hdv⟩,
      hrep, hφ', hφ', hlim, ?_⟩
    show y.lo.toNat + 96 ≤ t.noMem.regs.rsp.toBitVec.toNat
    omega
  · exact hacc
  ·
    intro s
    simp only [ConLecheX86.F2.Prove.F7.rmC, sepConj_emp]
    refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' =>
      sepExists_elim fun φ' => ?_
    refine entails_trans ?_ (sepExists_intro v)
    refine entails_trans ?_ (sepExists_intro σ')
    refine entails_trans ?_ (sepExists_intro x')
    refine entails_trans ?_ (sepExists_intro φ')
    simp only [sepConj_assoc]
    refine pure_elim fun hb => ?_
    obtain ⟨hrun, hres, hrep', hgeom, hext, hle, hext_pk⟩ := hb
    refine entails_trans ?_ (pure_intro ⟨?_, ?_, hrep', hgeom, hext, hle, hext_pk⟩)
    · exact fun _ hm => hm
    ·
      show (@ConLecheX86.Model.Ind.lvlsEq? RState T.I y.a.us y.a.vs) y.σ = _
      obtain ⟨la, hla⟩ := viewLs_some_of_decodeLs hdu
      obtain ⟨lb, hlb⟩ := viewLs_some_of_decodeLs hdv
      rw [ConLecheX86.F2.Prove.F11.Iota.lvlsEq_eq (I := T.I) ⟨T.store_eq, T.isEquivL_eq⟩ hla hlb,
        ← ConLecheX86.F2.Prove.F11.Iota.LvlEq.isEquivLsH_eq hla hlb]
      exact hrun
    ·
      show (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = _
      rw [BitVec.toNat_setWidth, hres, ← ocode_eq_ob3]
      have : ConLecheX86.Prove.Lvl.LvlC.ocode v < 2 ^ 32 := by
        unfold ConLecheX86.Prove.Lvl.LvlC.ocode; split <;> omega
      omega

end ConLecheX86.F2.Compose.Bridge
