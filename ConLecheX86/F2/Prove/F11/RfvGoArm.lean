import ConLecheX86.F2.Prove.F11.RfvGoSlot
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.HoleMStable
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvCode
import ConLecheX86.F2.Prove.F11.RfvGoCuts
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM

open_if_ns ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RfvCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rfv

/-- Close a branch whose taken condition (the last or the second last hypothesis) contradicts the tag fact. -/
macro "xtagno" hal:ident : tactic =>
  `(tactic| first
    | (rename_i hx; rw [$hal:ident] at hx; exact absurd hx (by decide))
    | (rename_i hx _; rw [$hal:ident] at hx; exact absurd hx (by decide)))

/-- The reservation of a compound arm (`r` = the entry's `rsp`): the five words it pushes, the rest. -/
theorem split40 (r : BitVec 64) {dd : Nat} (h40 : 40 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
        (memRegion (r - 40#64) 8 ∗ memRegion (r - BitVec.ofNat 64 dd) (dd - 40))))) := by
  rw [region_top_split (n := 8) (by omega) hd, show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    region_top_split (r := r - 8#64) (n := 8) (by omega) (by omega),
    show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by bv_omega,
    region_top_split (r := r - 16#64) (n := 8) (by omega) (by omega),
    show r - 16#64 - BitVec.ofNat 64 8 = r - 24#64 by bv_omega,
    region_top_split (r := r - 24#64) (n := 8) (by omega) (by omega),
    show r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 by bv_omega,
    region_top_split (r := r - 32#64) (n := 8) (by omega) (by omega),
    show r - 32#64 - BitVec.ofNat 64 8 = r - 40#64 by bv_omega]
  have e : r - 40#64 - BitVec.ofNat 64 (dd - 8 - 8 - 8 - 8 - 8) = r - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    omega
  rw [e, show dd - 8 - 8 - 8 - 8 - 8 = dd - 40 by omega]

/-- The rest of a compound arm's reservation as the callee's return cell and reservation `dd - 48`. -/
theorem split48 (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) (dd - 40) =
      memRegion (r - 48#64) 8 ∗ memRegion (r - 48#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  have ea : r - BitVec.ofNat 64 dd = r - 40#64 - BitVec.ofNat 64 (dd - 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    omega
  rw [ea, region_top_split (n := 8) (by omega) (by omega), show r - 40#64 - BitVec.ofNat 64 8 = r - 48#64 by bv_omega,
    show dd - 40 - 8 = dd - 48 by omega]

/-- `Grow` composes. -/
theorem grow_tr {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.tabs
  exact ⟨h2.len.trans h1.len, fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj),
    Nat.le_trans h1.top h2.top, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩⟩

/-- **The words of a viewed node are kept by a grown image.** -/
theorem word_kept {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hgr : Grow2 img img') {h : Nat}
    {v : NodeE} (hv : st.viewE? h = some v) {j : Nat} (hj : j < (Node.e v).words) :
    img'.us.getD (h + j) 0 = img.us.getD (h + j) 0 := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have h2 := (hok.wf.span h ent he).2
  rw [hn] at h2
  have h3 : h + j < h + (Node.e v).words := by omega
  exact hgr.old (h + j) (by rw [hok.top]; exact Nat.lt_of_lt_of_le h3 h2)

theorem unit_kept {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hgr : Grow2 img img') {h : Nat}
    {v : NodeE} (hv : st.viewE? h = some v) {j : Nat} (hj : j < (Node.e v).units) :
    img'.us.getD (h + j) 0 = img.us.getD (h + j) 0 := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have h2 := (hok.wf2.span h ent he).2
  rw [hn] at h2
  have h3 : h + j < h + (Node.e v).units := by omega
  exact hgr.old (h + j) (by rw [hok.top]; exact Nat.lt_of_lt_of_le h3 h2)

/-- The header word of a viewed node is kept by a grown image. -/
theorem hdr_kept {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hgr : Grow2 img img') {h : Nat}
    {v : NodeE} (hv : st.viewE? h = some v) : img'.us.getD h 0#32 = img.us.getD h 0#32 := by
  have := word_kept hok hgr hv (j := 0) (by have := words_e_ge v; omega)
  simpa using this

/-- **The ghost state after a recursive visit** from the ghost state `g` (the post of `goC` at `RA.sub x g`). -/
theorem GS.OK.after_go {V : Tables2} {x : RA V} {S : BitVec 64} {g : GS V} (hg : ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.OK x S g) {f : FvMap}
    (hfok : FvMapOK g.st f) {a r : Nat} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)}
    (ha : (g.st.decodeE a).isSome) (hrun : ConLecheX86.F2.Prove.F11.Replace.rfv f a g.st = some (r, st'))
    (haft : RAfter S (ConLecheX86.F2.Prove.F11.Rfv.GoM.RA.sub x g) st' img' vi' ws') :
    ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.OK x S ⟨st', img', vi', ws'⟩ ∧ Ext g.st st' ∧ (st'.decodeE r).isSome := by
  obtain ⟨hok, hvok, hvacc, hgr, hlen, hmemo, hst, hlive⟩ := haft
  have hg2 := ConLecheX86.F2.Prove.F11.Replace.rfv_grows hg.img.wf2 hfok ha hrun
  exact ⟨⟨hok, hvok, hvacc, grow_tr hg.grow hgr, Ext.trans hg.ext hg2.2.1, hlen, hmemo, hst,
    fun k hk hne => LiveFrom.trans (hg.live k hk hne) (hlive k hk hne)⟩, hg2.2.1, hg2.2.2⟩

/-- **The ghost state after a maker**: the store and its image grown, the area unchanged. -/
theorem GS.OK.after_mk {V : Tables2} {x : RA V} {S : BitVec 64} {g : GS V} (hg : ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.OK x S g) {st' : Store}
    {img' : StoreImg2} {vi' : V.Img} (hx : Ext g.st st') (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi')
    (hvacc : V.acc S vi') (hgr : Grow2 g.img img') : ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.OK x S ⟨st', img', vi', g.ws⟩ :=
  ⟨hok, hvok, hvacc, grow_tr hg.grow hgr, Ext.trans hg.ext hx, hg.len,
    hg.memo.mono (ConLecheX86.F2.Prove.F11.Rfv.HoleM.rfvP_mono hg.img.wf2 hx hok.wf2), hg.stamps, hg.live⟩

end ConLecheX86.F2.Prove.F11.Rfv.GoM
