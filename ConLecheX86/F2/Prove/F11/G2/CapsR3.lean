import ConLecheX86.F2.Prove.F11.G2.CapsCuts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.CrestIpwOwn
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.CapsR3
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.Caps
open_if_ns ConLecheX86.Prove.F11.G2.Caps
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.Caps

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

/-! ## Small facts -/

variable [XHost] in
variable [XHost] in
/-! ## The model's eta bit -/

section Regions

variable [XHost] (T : TierI)

/-- A callee's give-up is the function's (`ibC.out_end_of` at `capsC`). -/
theorem r_ctd_end {FA : RO → BitVec 64 → BlockShape → Prop} {nd : Nat} {a : IArgs T CapsA} {F : SepProp}
    {ra : Int64} {t t' st : MachineData} {pc : Int64}
    (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (capsC T FA nd).Outcome 0 a F ra t ⟨st, pc⟩ := by
  rw [capsC, ibWC_outcome]
  exact ConLecheX86.F2.Prove.F11.ibC.out_end_of T h h14 h15 hk hm

set_option maxHeartbeats 4000000 in
theorem r_ctd_pf {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (hfl : (flagsAtG T FA nd).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (a : IArgs T CapsA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T FA nd a R ra t).Region ((capsC T FA nd).Outcome 0 a R ra t) (.ctd g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
    ⟨hin, hH, hmod, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, haw, hws, hn, hn32, hrax, hgrt⟩ := hpre
  obtain ⟨⟨-, -, -, -, hφt, hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hWD, hWD24⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  rw [hts] at hsr hsw
  rw [← hr13] at hWD hWD24
  have h40x : WrOK (s.regs.r13.toBitVec + 40#64) 8 := by
    have := hWD24.sub 16 8 (by lia)
    rwa [show s.regs.r13.toBitVec + 24#64 + BitVec.ofNat 64 16 = s.regs.r13.toBitVec + 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have h48x : WrOK (s.regs.r13.toBitVec + 48#64) 8 := by
    have := hWD24.sub 24 8 (by lia)
    rwa [show s.regs.r13.toBitVec + 24#64 + BitVec.ofNat 64 24 = s.regs.r13.toBitVec + 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have h56x : WrOK (s.regs.r13.toBitVec + 56#64) 8 := by
    have := hWD24.sub 32 8 (by lia)
    rwa [show s.regs.r13.toBitVec + 24#64 + BitVec.ofNat 64 32 = s.regs.r13.toBitVec + 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hnz := ConLecheX86.Prove.F11.G2.Caps.r_ctd_nz a.a.p a.a.i a.a.isRec g.nz
  have hdoneM : Mdl T a g := ⟨hin, hH, hmod, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩
  have hdoneR : Regs T FA nd a t s := ⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB,
    ⟨s0, hs0, hargs, hacc⟩, hal⟩
  xstep 9
  ·
    rename_i hn1
    have hn1' : g.n ≠ 1 := by
      intro h; rw [h] at hn1; exact absurd hn1 (by decide)
    have heta : (capsA T a g.nz).eta = false := ConLecheX86.Prove.F11.G2.Caps.r_ctd_eta_n (by rw [← hn]; exact hn1')
    xcut (.done g)
    · exact ⟨hdoneR, hdoneM, haw, hws, hgrt⟩
    · rw [ConLecheX86.Prove.F11.G2.Caps.r_ctd_w0f heta hnz, hrax] at hm
      xsep hm
    · show MB < 2 * MB
      unfold MB; lia
  ·
    rename_i hn1 _ hrec
    have hrec' : a.a.isRec = true := by
      cases hb : a.a.isRec
      · exfalso
        rw [hb] at hr12
        have h0 : BitVec.setWidth 32 s.regs.r12.toBitVec = 0#32 := BitVec.eq_of_toNat_eq (by simpa using hr12)
        rw [h0] at hrec; exact absurd hrec (by decide)
      · rfl
    have heta : (capsA T a g.nz).eta = false := by
      show (capsV a.a.p a.a.i a.a.isRec g.nz).eta = false
      rw [hrec']; exact ConLecheX86.Prove.F11.G2.Caps.r_ctd_eta_rec
    xcut (.done g)
    · exact ⟨hdoneR, hdoneM, haw, hws, hgrt⟩
    · rw [ConLecheX86.Prove.F11.G2.Caps.r_ctd_w0f heta hnz, hrax] at hm
      xsep hm
    · show MB < 2 * MB
      unfold MB; lia
  rename_i hn1 _ hrec0 _ _ _ _
  have hn1' : g.n = 1 := by
    have := congrArg BitVec.toNat hn1
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by lia)] at this
    exact this
  have hlen1 : (capsA T a g.nz).ctors.length = 1 := by rw [← hn]; exact hn1'
  have hi : a.a.i < a.a.p.members.length := ConLecheX86.Prove.F11.G2.Caps.r_ctd_lt hlen1
  have hrec' : a.a.isRec = false := by
    cases hb : a.a.isRec
    · rfl
    · exfalso
      rw [hb] at hr12
      rw [hrec0] at hr12
      exact absurd hr12 (by decide)
  have hin' : InRO a.a.R s.regs.rbx.toBitVec g.hdr := by rw [hrbx]; exact hin
  have hrh : RdOK s.regs.rbx.toBitVec (8 * g.hdr.length) := ro_acc hRacc hin'
  obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := id hH
  have hhl8 : 8 < g.hdr.length := by rw [hhl]; decide
  obtain ⟨e, heIn, hel, hname, htype, hdty, hnidx, hnct, hlps, hcs⟩ := hMs a.a.i hi
  have hma : g.hdr.getD 6 0#64 + s.regs.rbp.toBitVec * 40#64 =
      ConLecheX86.Prove.F11.G2.shMembers g.hdr + BitVec.ofNat 64 (40 * a.a.i) := by
    unfold ConLecheX86.Prove.F11.G2.shMembers; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hrbp]; congr 1; lia
  have heIn' : InRO a.a.R (g.hdr.getD 6 0#64 + s.regs.rbp.toBitVec * 40#64) e := by rw [hma]; exact heIn
  have hre : RdOK (g.hdr.getD 6 0#64 + s.regs.rbp.toBitVec * 40#64) (8 * e.length) := ro_acc hRacc heIn'
  have hel4 : 4 < e.length := by rw [hel]; decide
  refine ConLecheX86.Prove.F11.G2.Caps.r_ctd_wpS_take hin' (by xent) ?_
  xstep 1
  refine ConLecheX86.Prove.F11.G2.Caps.r_ctd_wpS_give hin' (by xent) ?_
  generalize hA : g.hdr.getD 6 0#64 + s.regs.rbp.toBitVec * 40#64 = A at heIn' hre ⊢
  refine ConLecheX86.Prove.F11.G2.Caps.r_ctd_wpS_take heIn' (by xent) ?_
  xstep 1
  refine ConLecheX86.Prove.F11.G2.Caps.r_ctd_wpS_give heIn' (by xent) ?_
  xrun hk
  ·
    rename_i hidx
    have hidx' : (a.a.p.members[a.a.i]).nIdx ≠ 0 := by
      intro h0
      have h1 : hi32 e 1 = 0#32 := BitVec.eq_of_toNat_eq (by rw [hnidx, h0]; rfl)
      rw [show BitVec.setWidth 32 (e.getD 1 0#64 >>> 32) = hi32 e 1 from rfl, h1] at hidx
      exact absurd hidx (by decide)
    have heta : (capsA T a g.nz).eta = false := ConLecheX86.Prove.F11.G2.Caps.r_ctd_eta_idx hi hidx'
    xcut (.done g)
    · exact ⟨hdoneR, hdoneM, haw, hws, hgrt⟩
    · rw [ConLecheX86.Prove.F11.G2.Caps.r_ctd_w0f heta hnz, hrax] at hm
      xsep hm
    · show MB < 2 * MB
      unfold MB; lia
  rename_i hidx0
  have hnidx0 : (a.a.p.members[a.a.i]).nIdx = 0 := by
    rw [← hnidx]; show (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32)).toNat = 0; rw [hidx0]; rfl
  have hc1 : (a.a.p.members[a.a.i]).ctors.length = 1 :=
    (ConLecheX86.Prove.F11.G2.Caps.r_ctd_len (isRec := a.a.isRec) (nz := g.nz) hi).symm.trans hlen1
  have hetaY : (capsA T a g.nz).eta = (a.a.p.flagsAt a.a.i).hasEta := by
    show (capsV a.a.p a.a.i a.a.isRec g.nz).eta = _
    rw [hrec']; exact ConLecheX86.Prove.F11.G2.Caps.r_ctd_eta_yes hi hc1 hnidx0
  obtain ⟨⟨-, -, ⟨-, -, -, -, hFA⟩, -⟩, -⟩ := id hargs
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hφa : g.φ ≤ fuelTop := Nat.le_trans hφ hφt
  xcallK hfl with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨a.a.R, a.a.pa, a.a.p, a.a.i⟩⟩ :
      KArgs T.V FlA) (frame := F1)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    exact ⟨hrbx, hrbp, hFA, by
      show a.a.i < 2 ^ 32
      exact Nat.lt_trans hi (by rw [show a.a.p.members.length = a.a.p.k from rfl, ← hK]; exact (lo32 g.hdr 0).isLt)⟩
  case hrep => exact hrep
  case hn => exact hφa
  case htop => exact hφa
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka
  case hxacc => exact hRacc
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (r_ctd_end T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · iterate 15 apply any_absorb
      exact hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hm1' : (Except.ok (((a.a.p.flagsAt a.a.i).hasEta, a.a.p.boundedProp), g.σ) : Except Stop _) =
        .ok (v1, σ1) := hM1
    simp only [Except.ok.injEq, Prod.mk.injEq] at hm1'
    obtain ⟨h1, h2⟩ := hm1'
    subst h1 h2
    have hax : s1.regs.rax.toBitVec.getLsbD 12 = (a.a.p.flagsAt a.a.i).hasEta := hres1.1
    have hG1 : KGeom T.V g.x x1 := hgeo1
    have hΦ1 : φ1 ≤ g.φ := hφ1
    have hR1 : KRep T.V a.fe x1 g.σ := hrep1
    have hdoneM1 : Mdl T a ⟨g.σ, x1, φ1, g.rt, g.nz, g.hdr, g.j, g.ws, g.aw, g.n, g.cb⟩ :=
      ⟨hin, hH, hmod, hR1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hG1), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hG1, hext,
        Nat.le_trans hΦ1 hφ, ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, hrt, hroom⟩
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xrun hk
    ·
      rename_i hz
      have heta : (capsA T a g.nz).eta = false := by rw [hetaY, ← hax]; exact ConLecheX86.Prove.F11.G2.Caps.r_ctd_bit12_of_and hz
      xcut (.done ⟨g.σ, x1, φ1, g.rt, g.nz, g.hdr, g.j, g.ws, g.aw, g.n, g.cb⟩)
      · exact ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
          ⟨s0, hs0, hargs, hacc⟩, hal⟩, hdoneM1, haw, hws, hgrt⟩
      · rw [ConLecheX86.Prove.F11.G2.Caps.r_ctd_w0f heta hnz, hrax] at hm
        xsep hm
      · show MB < 2 * MB
        unfold MB; lia
    ·
      rename_i hne _
      have hne' : ¬(BitVec.setWidth 32 s1.regs.rax.toBitVec &&& 4096#32 = 0#32) := by
        intro h0; rw [h0] at hne; exact absurd hne (by decide)
      have heta : (capsA T a g.nz).eta = true := by rw [hetaY, ← hax]; exact ConLecheX86.Prove.F11.G2.Caps.r_ctd_bit12_of_and_ne hne'
      xcut (.done ⟨g.σ, x1, φ1, g.rt, g.nz, g.hdr, g.j, g.ws, g.aw, g.n, g.cb⟩)
      · exact ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
          ⟨s0, hs0, hargs, hacc⟩, hal⟩, hdoneM1, haw, hws, hgrt⟩
      · rw [ConLecheX86.Prove.F11.G2.Caps.r_ctd_w0t heta hnz, hrax] at hm
        xsep hm
      · show MB < 2 * MB
        unfold MB; lia

end Regions

end ConLecheX86.F2.Prove.F11.G2.Caps
