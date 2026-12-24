import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsJoinC
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoinBProof

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ClassesCtors

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO)
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors (code)

/-! ## The code from the JoinB point -/

section
variable [XHost]

omit [XHost] in
/-- A give-up's memory: the frame `R` beside anything. -/
theorem jb_end_any {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

omit [XHost] in
/-- A level-list handle that decodes is a level-list node. -/
theorem jb_lsNode {st : Store} {h : Handle} (hd : (st.decodeLs h).isSome) : FSpec.LsNode st h := by
  unfold Store.decodeLs at hd
  cases hv : st.viewLs? h with
  | none => rw [hv] at hd; simp at hd
  | some us => exact ⟨us, hv⟩

omit [XHost] in
/-- A factor of a memory fact dropped. -/
theorem jb_sat_drop {m : Mem 64} {P A Q : SepProp} (hm : m ⊨ P) (he : P ⊢ A ∗ Q) : m ⊨ Q :=
  SepProp.Satisfies.drop_left (SepProp.Satisfies.mono he hm)

omit [XHost] in
theorem jb_sat_conv {m : Mem 64} {P A B Q : SepProp} (hm : m ⊨ P) (he : P ⊢ A ∗ Q) (hab : A ⊢ B) : m ⊨ B ∗ Q :=
  SepProp.Satisfies.mono (entails_trans he (sepConj_mono_left hab)) hm

end

variable (T : TierI) [XHost]

set_option maxHeartbeats 4000000 in
theorem joinB_region {k : Nat} (hk : XInfixAt code k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd nI : Nat)
    (hnI : 176 + nI ≤ nd)
    (hct : (ConLecheX86.F2.Prove.F11.G4T.FSpec.ctorAtC T L nI).Meets 0 (Kraken.Labels.label! "ib_target_ctor_at"))
    (hJC : JoinCRegion T L k nd) :
    JoinBRegion T L k nd := by
  intro a R ra t G J Fl O B s hpre hmem
  have hpre0 := hpre
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hregs⟩ := hpre
  obtain ⟨⟨hcn, hMs, hdone, hcctl, hysle, ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrtA, hroom, henv⟩, hLlo, hrbx, hr12, hrbp,
    hr13, -⟩, ⟨hysl, hct0, htm, hasl, hLE, hErt⟩, hFi, hew, hfilt, hfvsl, hkl, hkok, hcwl, hKC, hCX, hmodel⟩ := hregs
  obtain ⟨⟨-, -, hccr, hrep0, hφt, hlim, hneed, hroom0⟩, hxa⟩ := id hargs
  obtain ⟨hka0, hra, -, harea⟩ := id hacc
  have henvB : B.g.x.env = a.x.env := henv
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hb152 : s.regs.rsp.toBitVec.toNat + 152 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 152) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 152#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 152) (by lia)
  rw [hts] at hsr hsw
  have hJ := jb_infix hk
  refine runs_of_wpS_cont hJ hmem ?_
  simp only [JoinBMem, CcKnot, CcCellsOpen]
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, htmq⟩ := jb_tm8 htm
  rw [htmq] at htm ⊢
  xrun hk
  have hctE : J.M.ctors[J.ys.length]'hysl = Fl.ct := by
    rw [List.getElem?_eq_getElem hysl] at hct0; exact Option.some.inj hct0
  refine jb_sat_pure (φ := TmOK J.M [w0, w1, w2, w3, w4, w5, w6, w7] ∧
    RdOK (a.a.msa + BitVec.ofNat 64 (64 * G.cw.length)) 64) (by xent) (fun hpA => ?_)
  obtain ⟨-, hrA⟩ := hpA
  refine jb_sat_pure (φ := Fl.as.length = J.M.nfs.length ∧
    RdOK (tmNfs [w0, w1, w2, w3, w4, w5, w6, w7]) (8 * Fl.as.length)) (by xent) (fun hpN => ?_)
  obtain ⟨-, har⟩ := hpN
  refine jb_open_cs (C := tmCtors [w0, w1, w2, w3, w4, w5, w6, w7]) (cs := J.M.ctors)
    (Loc := LocOf a.a.E J.M) (by xent) (fun cw hcs hloc hcr => ?_)
  have hX := jb_pieceX (A := a.a.msa + BitVec.ofNat 64 (64 * G.cw.length)) (as := Fl.as) (j := J.ys.length)
    htm hrA hcs hloc hcr hasl har hysl
  rw [hctE] at hX
  refine jb_addX (A := jbPiece (a.a.msa + BitVec.ofNat 64 (64 * G.cw.length)) J.M [w0, w1, w2, w3, w4, w5, w6, w7]
    cw Fl.as) (by unfold jbPiece; xent) (jb_ro_piece _ _ _ _ _) hX ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hml, -, -⟩ := hccr
  have hMmem : J.M ∈ a.a.ms := List.mem_of_getElem? hMs
  have hcmem : Fl.ct ∈ J.M.ctors := List.mem_of_getElem? hct0
  have hlive : LiveE B.g.σ.store Fl.ct.1.type := ((hml J.M hMmem).1 Fl.ct hcmem).ext hext
  have hlvl : FSpec.LsNode B.g.σ.store J.M.lvls :=
    jb_lsNode (ConLecheX86.Link.isSome_decodeLs_ext hext (hml J.M hMmem).2.2.1)
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 160) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  refine F2.Prove.F11.wpS_callIE T (F := ?F1) (by xtgt) hct
    (⟨a.S, a.B, a.fe, B.g.x, B.g.σ, B.g.φ, a.lo, a.lim, a.rb, B.g.rt, a.rl,
      ⟨a.a.msa + BitVec.ofNat 64 (64 * G.cw.length), J.M,
        tmCtors [w0, w1, w2, w3, w4, w5, w6, w7] + BitVec.ofNat 64 (24 * J.ys.length), Fl.ct, a.a.E⟩⟩ :
        IArgs T FSpec.CtA)
    ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta IAt
    dsimp only [FSpec.ctSig]
    xent
  case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
  case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
  case hregs =>
    refine ⟨?_, ?_, hlive, hlvl⟩
    · simp only [callEntry, Reg64s.get64, Reg64s.set64]
      exact hr12
    · simp only [callEntry, Reg64s.get64, Reg64s.set64]
  case hxargs =>
    show L.img B.g.x.env = a.a.E
    rw [henvB]; exact hxa
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (16 + nI) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrtA hroom.le2
  case hxacc => trivial
  case harea => exact harea8
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact jb_end_any hm' (by xent)
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hxp1
    refine wpS_nil (fun m hm => ?_)
    show Runs (joinCAddr k) _ _
    refine hJC a R ra t G J Fl O B ⟨v, ⟨σ1, x1, φ1, rt1⟩⟩ _
      ⟨⟨htsp, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hpre0.2, hM1, hres1.1, hres1.2, hrep1,
        hgeo1, hka1, hext1, hφ1, hext1_pk, hrt1, hroom1, hxp1⟩ ?_
    dsimp only [IAt, FSpec.ctSig] at hm
    have h1 := jb_sat_drop (A := TmajRO (a.a.msa + BitVec.ofNat 64 (64 * G.cw.length)) J.M ∗
      CsRO (tmCtors [w0, w1, w2, w3, w4, w5, w6, w7] + BitVec.ofNat 64 (24 * J.ys.length)) [Fl.ct]
        (LocOf a.a.E J.M)) hm (by xent)
    have h2 := jb_sat_conv h1 (by xent) (jb_piece_close htm hrA hcs hloc hcr hasl har)
    simp only [JoinCMem, CcKnot, CcCellsOpen, afterCall]
    rw [htmq]
    xsep h2

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
