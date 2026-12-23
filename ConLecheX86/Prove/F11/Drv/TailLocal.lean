import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.DgenLiveQ
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.StreamRO
import X86WP.Heap.LendContract
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv

theorem lends_own : ∀ Ro : RO, Lends (Dgen.ownCells Ro) (ROCells Ro)
  | [] => Lends.emp
  | c :: R => Lends.sepConj (Lends.pointsToWords64 c.1 c.2) (lends_own R)

theorem roCells_append : ∀ A B : RO, ROCells (A ++ B) = (ROCells A ∗ ROCells B)
  | [], B => by simp [ROCells]
  | c :: A, B => by simp only [List.cons_append, ROCells, roCells_append A B, sepConj_assoc]

theorem InRO.app {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) (R0 : RO) :
    InRO (R0 ++ R) a rec := by
  obtain ⟨c, hc, o, h1, h2, h3⟩ := h
  exact ⟨c, List.mem_append_right _ hc, o, h1, h2, h3⟩

theorem RsIn.app {R : RO} {a : BitVec 64} {rc : RecShape} (h : RsIn R a rc) (R0 : RO) : RsIn (R0 ++ R) a rc := by
  obtain ⟨e, rw, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨e, rw, InRO.app h1 R0, h2, h3, h4, h5, h6, h7, InRO.app h8 R0, h9⟩

def TailPL : PassLive := fun st q =>
  (∀ M ∈ q.cls, ∃ v, st.node? M.ind = some (.n v)) ∧ (∃ l, st.decodeL q.p.resSort = some l) ∧
    (∀ rc ∈ q.p.recs, RcLive st rc) ∧
    Dgen.GenLiveQ st q.p q.params q.tbl q.rd q.cls

def TabsQV [XHost] : TablesView := fun pa p qa Q r1 r2 =>
  ∃∗ ws : List (BitVec 64), ⌜Tbl.TQAt pa p Q qa ws ∧ 8 * ws.length = r2.toNat - r1.toNat ∧ qa = r1 ∧
      RdOK qa (8 * ws.length)⌝ ∗
    Tbl.TQCells qa ws

/-! ## The store facts survive the store's growth (`Store.Ext`) -/

section Ext

variable {st st' : Store}

theorem isSome_decodeL_ext' (hx : st.Ext st') {h : Handle} (hl : (st.decodeL h).isSome) :
    (st'.decodeL h).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hl
  rw [ConLecheX86.Link.decodeL_ext hx hu]; rfl

theorem isSome_decodeLs_ext' (hx : st.Ext st') {h : Handle} (hl : (st.decodeLs h).isSome) :
    (st'.decodeLs h).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hl
  rw [ConLecheX86.Link.decodeLs_ext hx hu]; rfl

theorem cvLiveN_ext (hx : st.Ext st') {cv : CValH} (h : G2.CVLiveN st cv) : G2.CVLiveN st' cv :=
  ⟨h.1.ext hx, h.2.1.ext hx, fun n hn => (h.2.2 n hn).ext hx⟩

theorem shapeLive_ext (hx : st.Ext st') {p : BlockShape} (h : G2.ShapeLive st p) : G2.ShapeLive st' p :=
  ⟨fun ms hm => ⟨cvLiveN_ext hx (h.1 ms hm).1, (h.1 ms hm).2.1.ext hx,
      fun c hc => cvLiveN_ext hx ((h.1 ms hm).2.2 c hc)⟩,
    h.2.1.ext hx, fun n hn => (h.2.2 n hn).ext hx⟩

theorem rcLive_ext' (hx : st.Ext st') {rc : RecShape} (h : RcLive st rc) : RcLive st' rc :=
  ⟨h.1.ext hx, fun r hr => (h.2 r hr).ext hx⟩

theorem nfLive_ext (hx : st.Ext st') {e : NestCtorNf} (h : Dgen.NfLive st e) : Dgen.NfLive st' e :=
  ⟨h.1.ext hx, isSome_decodeLs_ext' hx h.2.1, h.2.2.1.ext hx, fun x hx' => (h.2.2.2 x hx').ext hx⟩

theorem tmLiveG_ext (hx : st.Ext st') {M : TargetMajor} (h : Dgen.TmLiveG st M) : Dgen.TmLiveG st' M := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1.ext hx, isSome_decodeLs_ext' hx h2, fun hm => ?_, fun x hx' => (h4 x hx').ext hx,
    fun x hx' => (h5 x hx').ext hx, fun c hc => cvLiveN_ext hx (h6 c hc), fun e he => nfLive_ext hx (h7 e he)⟩
  obtain ⟨⟨v, hv⟩, ⟨vs, hvs⟩⟩ := h3 hm
  exact ⟨⟨v, hx.node? hv⟩, ⟨vs, hx.viewLs? hvs⟩⟩

theorem paramLvlsAt_ext (hx : st.Ext st') {lps : List Handle} {lv : Handle} (h : G4T.ParamLvlsAt st lps lv) :
    G4T.ParamLvlsAt st' lps lv := by
  obtain ⟨us, hl, hq, hv⟩ := h
  exact ⟨us, hl, fun q hq' => hx.node? (hq q hq'), hx.node? hv⟩

theorem GenLive.ext (hx : st.Ext st') {y : Dgen.GenA} (h : Dgen.GenLive st y) : Dgen.GenLive st' y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨shapeLive_ext hx h1, isSome_decodeL_ext' hx h2, fun rc hrc => ?_, h4.ext hx, paramLvlsAt_ext hx h5,
    fun x hx' => (h6 x hx').ext hx, fun e he => nfLive_ext hx (h7 e he), fun M hM => tmLiveG_ext hx (h8 M hM),
    fun sl hsl => ?_⟩
  · exact ⟨cvLiveN_ext hx (h3 rc hrc).1, fun r hr => ⟨((h3 rc hrc).2 r hr).1.ext hx, ((h3 rc hrc).2 r hr).2.ext hx⟩⟩
  · have := h9 sl hsl
    cases sl with
    | motive k => exact ⟨this.1.ext hx, isSome_decodeLs_ext' hx this.2.1, fun x hx' => (this.2.2 x hx').ext hx⟩
    | minor _ cn _ => exact this.ext hx

theorem TailPL.ext {q : BlockPass} (hx : st.Ext st') (h : TailPL st q) : TailPL st' q := by
  obtain ⟨h1, ⟨l, hl⟩, h3, h4⟩ := h
  exact ⟨fun M hM => (h1 M hM).elim fun v hv => ⟨v, hx.node? hv⟩, ⟨l, ConLecheX86.Link.decodeL_ext hx hl⟩,
    fun rc hrc => rcLive_ext' hx (h3 rc hrc), Dgen.GenLiveQ.ext hx h4⟩

end Ext

end ConLecheX86.Prove.F11.Drv
