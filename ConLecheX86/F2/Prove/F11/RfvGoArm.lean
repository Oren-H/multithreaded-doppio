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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rfv.GoM
open ConLecheX86.F2.Prove.Walk.Wn (NumSt Place IsPlace)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says)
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
  rw [region_top_split (n := 8) (by lia) hd, show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    region_top_split (r := r - 8#64) (n := 8) (by lia) (by lia),
    show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r - 16#64) (n := 8) (by lia) (by lia),
    show r - 16#64 - BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r - 24#64) (n := 8) (by lia) (by lia),
    show r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r - 32#64) (n := 8) (by lia) (by lia),
    show r - 32#64 - BitVec.ofNat 64 8 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have e : r - 40#64 - BitVec.ofNat 64 (dd - 8 - 8 - 8 - 8 - 8) = r - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [e, show dd - 8 - 8 - 8 - 8 - 8 = dd - 40 by lia]

/-- The rest of a compound arm's reservation as the callee's return cell and reservation `dd - 48`. -/
theorem split48 (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) (dd - 40) =
      memRegion (r - 48#64) 8 ∗ memRegion (r - 48#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  have ea : r - BitVec.ofNat 64 dd = r - 40#64 - BitVec.ofNat 64 (dd - 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, region_top_split (n := 8) (by lia) (by lia), show r - 40#64 - BitVec.ofNat 64 8 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dd - 40 - 8 = dd - 48 by lia]

/-- `Grow` composes. -/
theorem grow_tr {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := ConLecheX86.Prove.Store.Grow2.comp h1 h2

/-- **The words of a viewed node are kept by a grown image.** -/
theorem word_kept {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hgr : Grow2 img img') {h : Nat}
    {v : NodeE} (hv : st.viewE? h = some v) {j : Nat} (hj : j < (Node.e v).words) :
    img'.us.getD (h + j) 0 = img.us.getD (h + j) 0 := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have h2 := (hok.wf.span h ent he).2
  rw [hn] at h2
  have h3 : h + j < h + (Node.e v).words := by lia
  exact hgr.old (h + j) (by rw [hok.top]; exact Nat.lt_of_lt_of_le h3 h2)

theorem unit_kept {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hgr : Grow2 img img') {h : Nat}
    {v : NodeE} (hv : st.viewE? h = some v) {j : Nat} (hj : j < (Node.e v).units) :
    img'.us.getD (h + j) 0 = img.us.getD (h + j) 0 := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have h2 := (hok.wf2.span h ent he).2
  rw [hn] at h2
  have h3 : h + j < h + (Node.e v).units := by lia
  exact hgr.old (h + j) (by rw [hok.top]; exact Nat.lt_of_lt_of_le h3 h2)

/-- The header word of a viewed node is kept by a grown image. -/
theorem hdr_kept {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hgr : Grow2 img img') {h : Nat}
    {v : NodeE} (hv : st.viewE? h = some v) : img'.us.getD h 0#32 = img.us.getD h 0#32 := by
  have := word_kept hok hgr hv (j := 0) (by have := words_e_ge v; lia)
  simpa using this

/-- **The ghost state after a recursive visit** from the ghost state `g` (the post of `goC` at `RA.sub x g`). -/
theorem GS.OK.after_go {V : Tables2} {x : RA V} {S : BitVec 64} {g : GS V} (hg : ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.OK x S g) {f : FvMap}
    (hfok : FvMapOK g.st f) {a r : Nat} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : NumSt}
    (ha : (g.st.decodeE a).isSome) (hrun : ConLecheX86.F2.Prove.F11.Replace.rfv f a g.st = some (r, st'))
    (haft : RAfter S (ConLecheX86.F2.Prove.F11.Rfv.GoM.RA.sub x g) st' img' vi' ws') :
    ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.OK x S ⟨st', img', vi', ws'⟩ ∧ Ext g.st st' ∧ (st'.decodeE r).isSome := by
  obtain ⟨hok, hvok, hvacc, hgr, hmemo, hmark⟩ := haft
  have en : g.nst.num = x.nst.num := hg.memo.num
  have hmemo' : RfvM x.F st' x.nst.num ws' := en ▸ hmemo
  have hg2 := ConLecheX86.F2.Prove.F11.Replace.rfv_grows hg.img.wf2 hfok ha hrun
  exact ⟨⟨hok, hvok, hvacc, grow_tr hg.grow hgr, Ext.trans hg.ext hg2.2.1, hmemo', hmark.trans hg.mark⟩, hg2.2.1, hg2.2.2⟩

theorem GS.OK.after_mk {V : Tables2} {x : RA V} {S : BitVec 64} {g : GS V} (hg : ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.OK x S g) {st' : Store}
    {img' : StoreImg2} {vi' : V.Img} (hx : Ext g.st st') (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi')
    (hvacc : V.acc S vi') (hgr : Grow2 g.img img') : ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.OK x S ⟨st', img', vi', g.nst⟩ :=
  ⟨hok, hvok, hvacc, grow_tr hg.grow hgr, Ext.trans hg.ext hx,
    hg.memo.mono (Says.mono (ConLecheX86.F2.Prove.F11.Rfv.HoleM.rfvP_mono hg.img.wf2 hx hok.wf2)), hg.mark⟩

theorem back5 {r p a b c d e f : BitVec 64} {dd : Nat} {R : SepProp} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) (hp : p = r - 40#64) :
    memRegion (p - 8) 8 ∗ (memRegion (p - 8 - BitVec.ofNat 64 (dd - 48)) (dd - 48) ∗
      (((r - 8#64) ↦₆₄ a) ∗ ((r - 16#64) ↦₆₄ b) ∗ ((r - 24#64) ↦₆₄ c) ∗ ((r - 32#64) ↦₆₄ d) ∗ ((r - 40#64) ↦₆₄ e) ∗ (r ↦₆₄ f) ∗ R)) ⊢
      (r ↦₆₄ f) ∗ (memRegion (r - BitVec.ofNat 64 dd) dd ∗ R) := by
  subst hp
  rw [split40 r (by lia) hd, split48 r h48 hd, show r - 40#64 - 8 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) ?_
  exact Entails.of_eq (by ac_rfl)

theorem back5' {r p a b c d e f : BitVec 64} {dd : Nat} {R : SepProp} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) (hp : r = p + 40#64) :
    memRegion (p - 8) 8 ∗ (memRegion (p - 8 - BitVec.ofNat 64 (dd - 48)) (dd - 48) ∗
      (((p + 40#64) ↦₆₄ f) ∗ ((p + 32#64) ↦₆₄ a) ∗ ((p + 24#64) ↦₆₄ b) ∗ ((p + 16#64) ↦₆₄ c) ∗ ((p + 8#64) ↦₆₄ d) ∗ (p ↦₆₄ e) ∗ R)) ⊢
      (r ↦₆₄ f) ∗ (memRegion (r - BitVec.ofNat 64 dd) dd ∗ R) := by
  subst hp
  have h := back5 (r := p + 40#64) (p := p) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) (R := R) h48 hd (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  rw [show p + 40#64 - 8#64 = p + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show p + 40#64 - 16#64 = p + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show p + 40#64 - 24#64 = p + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show p + 40#64 - 32#64 = p + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show p + 40#64 - 40#64 = p by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  refine entails_trans ?_ h
  exact Entails.of_eq (by ac_rfl)

variable [XHost]

theorem back1 {r p a f : BitVec 64} {dd : Nat} {R : SepProp} (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) (hp : p = r - 8#64) :
    memRegion (p - 8) 8 ∗ (memRegion (p - 8 - BitVec.ofNat 64 (dd - 16)) (dd - 16) ∗ (((r - 8#64) ↦₆₄ a) ∗ (r ↦₆₄ f) ∗ R)) ⊢
      (r ↦₆₄ f) ∗ (memRegion (r - BitVec.ofNat 64 dd) dd ∗ R) := by
  subst hp
  rw [split16 r h16 hd, show r - 8#64 - 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  exact Entails.of_eq (by ac_rfl)

theorem kid_way {V : Tables2} {dm dd d : Nat} {x : RA V} {R F : SepProp} {ra ra' : Int64} {t s : MachineData} {m : Mem 64} {st : MachineState} {g : GS V} {a : Handle}
    (h : RBack goRun d (RA.sub x g) F ra' (callEntry { s with dmem := m } ra') st) (hg : GS.OK x t.regs.r14.toBitVec g)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hbx : s.regs.rbx = t.regs.rbx) (h12 : s.regs.r12 = t.regs.r12) (hk : Kept t s) (ha : s.regs.rdi.toBitVec.toNat = a)
    (hl : ∀ st', Replace.Left (Replace.rfv (fOf x t) a) g.st st' → Replace.Left (Replace.rfv (fOf x t) (hOf t)) x.st st')
    (hup : memRegion (s.regs.get64 .rsp - 8) 8 ∗ (memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ F) ⊢
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ R)) : GoOut V dm dd x R ra t st := by
  refine Or.inr (h.up rfl rfl hg.memo.num hg.mark hg.grow h14 h15 hbx hk (fun st' hl' => hl st' ?_) hup)
  have e : goRun (RA.sub x g) (callEntry { s with dmem := m } ra') = Replace.rfv (fOf x t) a := by
    funext st0
    show Replace.rfv (FvMap.atLevel x.F s.regs.r12.toBitVec.toNat) s.regs.rdi.toBitVec.toNat st0 = _
    rw [h12, ha]
  rw [e] at hl'
  exact hl'

end ConLecheX86.F2.Prove.F11.Rfv.GoM
