import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersStep
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.ReduceMembers

open ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode

section Machine

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem mem_sortexit (nd : Nat) (a : IArgs T RMA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GM T)
    (s : MachineData) (hpre : MemRegs T nd a t s g) (hlt : g.i < a.a.p.members.length)
    (s1 : MachineData) (v1 : Nat) (x1 : KImg T.V) (φ1 : Nat) (w : NodeE)
    (hM1 : @piResult RState T.I coreWalkFuel a.a.p.members[g.i].cvT.type g.σ = .ok (v1, g.σ))
    (hrep1 : KRep T.V a.fe x1 g.σ) (hgeo1 : KGeom T.V g.x x1) (hφ1 : φ1 ≤ g.φ)
    (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store g.σ.store g.x.img x1.img) (hka1 : KAcc T.V a.S a.B x1)
    (hw : g.σ.store.viewE? v1 = some w) (hrax1 : s1.regs.rax.toBitVec.toNat = v1)
    (hix : s1.regs.rax.toBitVec.toNat < x1.img.us.length)
    (htag : BitVec.setWidth 8 (x1.img.us.getD s1.regs.rax.toBitVec.toNat 0#32) = 3#8) :
    ExitS (fun a_1 s' => Runs a_1 s' ((cuts T nd a R ra t).Tgt ((rmIC T nd).Outcome 0 a R ra t) (a.a.p.k - g.i)))
      (Kraken.Labels.label! "ib_reduce_members__mem")
      {
        regs :=
          { rax := s1.regs.rax, rbx := s.regs.rbx, rcx := s1.regs.rcx, rdx := s1.regs.rdx, rsi := s1.regs.rsi,
            rdi := s1.regs.rdi, rsp := s.regs.rsp, rbp := { toBitVec := s.regs.rbp.toBitVec + 40#64 },
            r8 := s1.regs.r8, r9 := s1.regs.r9, r10 := s1.regs.r10, r11 := s1.regs.r11, r12 := s.regs.r12,
            r13 := { toBitVec := s.regs.r13.toBitVec - 1#64 }, r14 := s.regs.r14, r15 := s.regs.r15 },
        zmms := s1.zmms,
        status := Flags.dec s.regs.r13.toBitVec (decide (18446744073709551616 ≤ 40 + s.regs.rbp.toBitVec.toNat)),
        df := false, dmem := s1.dmem }
      (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x1.img.us ∗
            (a.S + 72#64) ↦₆₄ BitVec.ofNat 64 x1.img.top ∗
              (a.S + 80#64) ↦₆₄ BitVec.ofNat 64 x1.img.limit ∗ ((a.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x1.img.limit - 3)) ∗
                HotCellsApp2 a.S x1.img.tapp ∗
                  HotCellsLam2 a.S x1.img.tlam ∗
                    HotCellsPi2 a.S x1.img.tpi) ∗
          T.V.T.cells a.S x1.tv ∗
            T.V.envCells a.S a.B x1.env ∗
              ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x1.hs ∗
                T.V.keptCells a.S a.B x1.kept) ∗
        KnotWords a.S a.lim φ1 false ∗
          memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
            ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec ∗
                (s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec ∗
                  (s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec ∗
                    (s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec ∗
                      (s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec ∗
                        memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
                          memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
              IbRoom a.S a.rb g.rt a.rl ∗
                ROCells a.a.R ∗
                  a.a.b.cells ∗
                    a.rt ↦₆₄* hdrN a.a.hdr a.rt ∗
                      (a.rt + 72#64) ↦₆₄* g.dn ∗
                        s.regs.rbp.toBitVec ↦₆₄* List.drop (5 * g.i) a.a.mw ∗
                          memRegion (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k))
                              (g.rt.toNat - (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k)).toNat) ∗
                            R).Satisfies := by
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩, hrbp, hr13, hr12, hik,
    hdone, hlv, hdnl, hdn1, hdn2, hrep, hgeo, hka, hext, hφ, hext_pk, hrtk, hroom⟩ := id hpre
  obtain ⟨-, -, ⟨hdi0, hIh, hSH, hIm, hml, hlive, hbtop⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨hnm, hty, hnI, hlps⟩ := hMsW g.i hlt
  have hik' : g.i < a.a.p.k := hlt
  have hmemb : a.a.p.members[g.i] ∈ a.a.p.members := List.getElem_mem hlt
  have hrl := a.rl.isLt
  have hgl := hroom.le2
  have hrt72 : (a.rt + 72#64).toNat = a.rt.toNat + 72 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hrbpN : s.regs.rbp.toBitVec.toNat = a.rt.toNat + 72 + 40 * g.i := by
    rw [hrbp, BitVec.toNat_add (a.rt + 72#64), hrt72, BitVec.toNat_ofNat]; omega
  have hLl : (a.a.mw.drop (5 * g.i)).length = 5 * (a.a.p.k - g.i) := by
    rw [List.length_drop, hml]; omega
  have hv32 : v1 < 2 ^ 32 :=
    ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 (by show (g.σ.store.viewE? v1).isSome = true; rw [hw]; rfl)
  have htg : (x1.img.us.getD v1 0#32).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e w) :=
    ConLecheX86.F2.Prove.F11.viewE_tag hrep1.1.arena hw
  rw [hrax1] at htag
  have h3 : ConLecheX86.Prove.Store.tagOf (.e w) = 3 := by
    have h8 := congrArg BitVec.toNat htag
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h8
    rw [← htg]; omega
  obtain ⟨u0, rfl⟩ := tag_sort h3
  have hred := rm_sort T (mode := a.a.mode) (fe := a.fe) (ms := a.a.p.members[g.i]) (nP := a.a.p.nP) hM1 hw
  have hdone' := ConLecheX86.F2.Prove.F11.InstPis.Done.step hlt hdone hred
  have hlv' : ∀ ms ∈ g.vs ++ [a.a.p.members[g.i]], LiveE g.σ.store ms.cvT.type := by
    intro ms hms
    rcases List.mem_append.mp hms with h | h
    · exact hlv ms h
    · rw [List.mem_singleton.mp h]; exact (((hlive.1 _ hmemb).1.1).ext hext).2
  have hml1 : 5 * (g.i + 1) ≤ a.a.mw.length := by rw [hml]; omega
  have hdF := dn_facts (w := (List.drop (5 * g.i) a.a.mw).getD 0 0#64) (m' := a.a.p.members[g.i])
    hml1 hdnl hdn1 hdn2 hdone.1 (by rw [getD_drop64, Nat.add_zero])
    (by rw [getD_drop64, Nat.add_zero]; exact hty)
  rw [set0_self] at hdF
  xcut (.mem ⟨g.i + 1, g.σ, x1, φ1, g.rt, g.vs ++ [a.a.p.members[g.i]], g.dn ++ (a.a.mw.drop (5 * g.i)).take 5⟩)
  · refine ⟨⟨htsp, hrbx, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16,
      hMsW⟩, ?_, ?_, hr12, hik', hdone', hlv', hdF.1, hdF.2.1, hdF.2.2, hrep1,
      ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hka1, hext, Nat.le_trans hφ1 hφ,
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (Store.Ext.refl _) hext_pk hext1_pk, hrtk, hroom⟩
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hrbpN, BitVec.toNat_add (a.rt + 72#64), hrt72]
      simp only [BitVec.toNat_ofNat]
      omega
    · rw [BitVec.toNat_sub, hr13]
      simp only [BitVec.toNat_ofNat]
      omega
  · rw [show s.regs.r15.toBitVec = a.B by rw [h15, hB],
      show s.regs.r14.toBitVec + 8192#64 = a.S + 8192#64 by rw [h14, hS]] at hm
    have hr : s.regs.rbp.toBitVec = (a.rt + 72#64) + BitVec.ofNat 64 (8 * g.dn.length) := by
      rw [hrbp, hdnl, show 8 * (5 * g.i) = 40 * g.i by omega]
    have hl5 : 5 ≤ (a.a.mw.drop (5 * g.i)).length := by rw [hLl]; omega
    have hd5 : (a.a.mw.drop (5 * g.i)).drop 5 = a.a.mw.drop (5 * (g.i + 1)) := by
      rw [List.drop_drop, show 5 * g.i + 5 = 5 * (g.i + 1) by omega]
    have hm2 := sat_ent hm (by xent) (by rw [dn_mem _ _ _ _ hr hl5]; exact SepProp.entails_refl _ :
      ((a.rt + 72#64) ↦₆₄* g.dn) ∗ (s.regs.rbp.toBitVec ↦₆₄* a.a.mw.drop (5 * g.i)) ⊢
      ((a.rt + 72#64) ↦₆₄* (g.dn ++ (a.a.mw.drop (5 * g.i)).take 5)) ∗
      ((s.regs.rbp.toBitVec + 40#64) ↦₆₄* (a.a.mw.drop (5 * g.i)).drop 5))
    rw [hd5] at hm2
    delta Frame
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    xsep hm2
  · omega

end Machine

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
