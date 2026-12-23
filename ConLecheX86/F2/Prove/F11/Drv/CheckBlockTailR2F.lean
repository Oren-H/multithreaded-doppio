import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCuts
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck
import ConLecheX86.Prove.F11.Drv.ROCoh
import ConLecheX86.Prove.F11.StreamKCheckC
import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.TailModel
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRulesShape
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.R2F
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

open_if_ns ConLecheX86.F2.Prove.F11.Drv

/-! ## Chunks added in front -/

theorem lpsIn_app {R : RO} {L : BitVec 64} {lps : List Handle} (h : LpsIn R L lps) (R0 : RO) :
    LpsIn (R0 ++ R) L lps := by
  obtain ⟨lw, h1, h2⟩ := h
  exact ⟨lw, InRO.app h1 R0, h2⟩

theorem msEntry_app {R : RO} {mw cw : List (BitVec 64)} {t : Nat} {ms : MemberShape}
    (h : MsEntry R mw cw t ms) (R0 : RO) : MsEntry (R0 ++ R) mw cw t ms :=
  ⟨h.name, h.dname, h.type, h.dtype, h.nidx, h.nctors, h.cbound, h.ctor, lpsIn_app h.lps R0, h.dlps⟩

theorem shapeIn_app {R : RO} {a : BitVec 64} {p : BlockShape} {hdr mw cw : List (BitVec 64)}
    (h : Drv.ShapeIn R a p hdr mw cw) (R0 : RO) : Drv.ShapeIn (R0 ++ R) a p hdr mw cw :=
  ⟨InRO.app h.hdrIn R0, h.hlen, InRO.app h.mwIn R0, h.mlen, InRO.app h.cwIn R0, h.k, h.nc, h.np, h.nr,
    h.resSort, h.large, h.isProp, h.flags, fun t ht => msEntry_app (h.mem t ht) R0, h.fl,
    fun j hj => RsIn.app (h.recs j hj) R0⟩

theorem csIn_app {R : RO} {b : Blk} {a : BitVec 64} {c : CValH × Nat} (h : G2.CsIn R b a c) (R0 : RO) :
    G2.CsIn (R0 ++ R) b a c := by
  obtain ⟨cw, h1, h2⟩ := h
  exact ⟨cw, InRO.app h1 R0, h2⟩

theorem msIn_app {R : RO} {b : Blk} {cs a : BitVec 64} {ms : MemberShape} (h : G2.MsIn R b cs a ms) (R0 : RO) :
    G2.MsIn (R0 ++ R) b cs a ms := by
  obtain ⟨e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨e, InRO.app h1 R0, h2, h3, h4, h5, h6, h7, h8, fun j hj => csIn_app (h9 j hj) R0⟩

theorem shapeHdr_app {R : RO} {b : Blk} {p : BlockShape} {hdr : List (BitVec 64)} (h : G2.ShapeHdr R b p hdr)
    (R0 : RO) : G2.ShapeHdr (R0 ++ R) b p hdr := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, lpsIn_app h6 R0, fun i hi => msIn_app (h7 i hi) R0⟩

theorem shapeRd_app {R : RO} {b : Blk} {a : BitVec 64} {p : BlockShape} (h : ShapeRd R b a p) (R0 : RO) :
    ShapeRd (R0 ++ R) b a p := by
  obtain ⟨hdr, mw, cw, h1, h2, ⟨rs, h3, h4⟩, h5, h6⟩ := h
  refine ⟨hdr, mw, cw, shapeIn_app h1 R0, shapeHdr_app h2 R0, ⟨rs, InRO.app h3 R0, h4⟩, h5, fun j hj => ?_⟩
  obtain ⟨e, he1, he2, he3, he4⟩ := h6 j hj
  exact ⟨e, InRO.app he1 R0, he2, he3, he4⟩

theorem g2shapeIn {R : RO} {b : Blk} {a : BitVec 64} {p : BlockShape} (h : ShapeRd R b a p) :
    G2.ShapeIn R b a p := by
  obtain ⟨hdr, mw, cw, h1, h2, -⟩ := h
  exact ⟨hdr, h1.hdrIn, h2⟩

/-! ## `ib_block_nested_bit` (`RecK.nbC`) -/

/-- **The OUT part of `Dgen.GOut`** as the lemmas below take it (holds of v1 and of v2: both start so). -/
theorem gOut_out {R : RO} {R32 : Dgen.RO32} {b : Blk} {o : BitVec 64} {gs : List GE}
    (hg : Dgen.GOut R R32 b o gs) :
    ∃ ow, InRO R o ow ∧ ow.length = 1 + 4 * gs.length ∧ OutN gs ow ∧
      ∀ j (hj : j < gs.length), OeIn R (o + BitVec.ofNat 64 (8 + 32 * j)) gs[j] := by
  obtain ⟨ow, how, hol, hon, hj⟩ := hg
  exact ⟨ow, how, hol, hon, fun j hjl => (hj j hjl).1⟩

theorem oeNames_of {R : RO} {o : BitVec 64} {gs : List GE}
    (hnm : ∀ j (hj : j < gs.length), ∃ e, InRO R (o + BitVec.ofNat 64 (8 + 32 * j)) e ∧ e.length = 4 ∧
      (lo32 e 0).toNat = gs[j].1.name) : OeNames R o gs := by
  intro j hjl
  obtain ⟨e, he, hl, hname⟩ := hnm j hjl
  exact ⟨e, he, by omega, hname⟩

theorem recsIn_of {R Ro : RO} {b : Blk} {p1 o : BitVec 64} {p : BlockShape} {gs : List GE}
    {ow : List (BitVec 64)} (hs : ShapeRd R b p1 p) (how : InRO (Ro ++ R) o ow)
    (hol : ow.length = 1 + 4 * gs.length) (hon : OutN gs ow)
    (hoe : ∀ j (hj : j < gs.length), OeIn (Ro ++ R) (o + BitVec.ofNat 64 (8 + 32 * j)) gs[j]) :
    RecsIn (Ro ++ R) p1 o p.recs gs := by
  obtain ⟨hdr, mw, cw, h1, -⟩ := hs
  exact ConLecheX86.F2.Prove.F11.StreamRecsCheck.recsIn_iff.mpr ⟨hdr, ow, InRO.app h1.hdrIn Ro, h1.hlen, h1.nr,
    fun j hj' => RsIn.app (h1.recs j hj') Ro, how, hol, hon, hoe⟩

/-! ## `ib_stream_k_check` (`StreamKCheck.KRecsIn`) -/

/-- A run of a record of the chunks is a record of the chunks (as `StreamKCheck.InRO.run`). -/
theorem inRO_run {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) (i L : Nat)
    (hL : i + L ≤ rec.length) : InRO R (a + BitVec.ofNat 64 (8 * i)) ((rec.drop i).take L) := by
  obtain ⟨c, hc, o, rfl, hl, hr⟩ := h
  refine ⟨c, hc, o + i, ?_, ?_, ?_⟩
  · rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · simp only [List.length_take, List.length_drop]; omega
  · have hmin : min L (rec.length - i) = L := by omega
    simp only [List.length_take, List.length_drop, hmin]
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_take, List.getElem?_drop]
    by_cases hk : k < L
    · have hk2 : i + k < rec.length := by omega
      have e : rec[i + k]? = c.2[o + (i + k)]? := by
        conv => lhs; rw [hr]
        simp only [List.getElem?_take, List.getElem?_drop, hk2, ↓reduceIte]
      simp only [hk, ↓reduceIte, e, Nat.add_assoc]
    · simp only [hk, ↓reduceIte]

theorem tmMember_of {M : TargetMajor} {tw : List (BitVec 64)} (h : TmMemberS M tw) : TmMember M tw := by
  unfold TmMemberS at h
  unfold TmMember
  cases hm : M.member with
  | none => rw [hm] at h; exact h
  | some i =>
    rw [hm] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨fun h3 => ?_, h1⟩
    rw [h3] at h1
    simp at h1
    omega

theorem csNF_of {M : TargetMajor} {cw : List (BitVec 64)} (h : CsAt M.ctors cw) : CsNF M cw :=
  ⟨h.1, fun j hj => (h.2 j hj).2⟩

/-- **The OE entry `j`'s TMAJ address is the OUT list's word `1 + 4 j + 2`** at coherent chunks. -/
theorem oeTmaj_eq {R : RO} {o : BitVec 64} {ow e : List (BitVec 64)} {j : Nat} (hc : ROCoh R)
    (how : InRO R o ow) (hl : 1 + 4 * j + 4 ≤ ow.length) (he : InRO R (o + BitVec.ofNat 64 (8 + 32 * j)) e)
    (hel : e.length = oeWordsS) : oeTmaj e = ow.getD (1 + 4 * j + 2) 0#64 := by
  have hr := inRO_run how (1 + 4 * j) 4 hl
  rw [show 8 * (1 + 4 * j) = 8 + 32 * j by omega] at hr
  have heq : e = (ow.drop (1 + 4 * j)).take 4 :=
    hc _ _ _ he hr (by rw [hel, List.length_take, List.length_drop]; unfold oeWordsS; omega)
  rw [heq]
  simp only [oeTmaj, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  simp

theorem krecs_of {R Ro : RO} {b : Blk} {p1 o : BitVec 64} {p : BlockShape} {gs : List GE}
    {ow : List (BitVec 64)} (hs : ShapeRd R b p1 p) (how : InRO (Ro ++ R) o ow)
    (hol : ow.length = 1 + 4 * gs.length) (hon : OutN gs ow)
    (hoe : ∀ j (hj : j < gs.length), OeIn (Ro ++ R) (o + BitVec.ofNat 64 (8 + 32 * j)) gs[j])
    (hc : ROCoh (Ro ++ R)) : StreamKCheck.KRecsIn (Ro ++ R) p1 o p p.recs gs := by
  obtain ⟨hdr, mw, cw, h1, -, -, hnr, hrs⟩ := hs
  refine ⟨hdr, ow, InRO.app h1.hdrIn Ro, h1.hlen, h1.nr, hnr, fun j hj' => ?_, how, hol, hon, fun j hjl => ?_⟩
  · obtain ⟨e, he1, he2, he3, he4⟩ := hrs j hj'
    exact ⟨e, InRO.app he1 Ro, he2, he3, he4⟩
  · obtain ⟨e, rw, he, hel, -, -, htm, -⟩ := hoe j hjl
    have hadr := oeTmaj_eq hc how (by rw [hol]; omega) he hel
    obtain ⟨tw, cw', ht1, ht2, ht3, ht4, ht5, ht6⟩ := htm
    rw [hadr] at ht1
    exact ⟨tw, cw', ht1, ht2, tmMember_of ht3, ht4, ht5, csNF_of ht6⟩

end ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.R2F
