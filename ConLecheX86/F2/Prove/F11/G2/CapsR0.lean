import ConLecheX86.F2.Prove.F11.G2.CapsCuts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.CapsR0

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

section Proof

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
theorem r_entry_pf {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (hfz : (formerShapeG T nd).Meets 0 (Kraken.Labels.label! "ib_former_shape"))
    (a : IArgs T CapsA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T FA nd a R ra t).Region ((capsC T FA nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨⟨hdi, hshape, hlive⟩, hsi, hdx, hcx, hfa⟩, hrep, hφ, hlim, hneed, hroom⟩, -⟩ := id hargs
  obtain ⟨hka, hra, ⟨hro, hw0, hw3⟩, harea⟩ := id hacc
  obtain ⟨hdr, hin, hsh⟩ := hshape
  have hneed' : a.lo.toNat + (48 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) h40
  have hrh : RdOK s.regs.rdi.toBitVec (8 * hdr.length) := by rw [hdi]; exact ro_acc hro hin
  rw [← hcx] at hw0 hw3
  simp only [capsC, capsSig]
  delta ibWC ibC MachineData.noMem
  dsimp only
  rw [← hsp, frame5' h40, ← hcx, split40, ro_eq hin, ← hdi]
  have hhl : hdr.length = 9 := hsh.1
  have hk0 : (lo32 hdr 0).toNat = a.a.p.members.length := hsh.2.1
  have h2 : (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0))).toNat = a.a.p.members.length := by
    rw [← hk0, BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  have hnp : (hi32 hdr 1).toNat = a.a.p.nP := hsh.2.2.1
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hr12 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)) =
      BitVec.setWidth 32 s.regs.rdx.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp
  by_cases hik : a.a.i < a.a.p.members.length
  · obtain ⟨e, hine, hel, hn0, ht0, hd1, hx1, hc2, hlps, hcs⟩ := hsh.2.2.2.2.2.2 a.a.i hik
    have hma : ConLecheX86.Prove.F11.G2.shMembers hdr + BitVec.ofNat 64 (40 * a.a.i) = hdr.getD 6 0#64 + s.regs.rsi.toBitVec * 40#64 := by
      rw [← hsi]; show hdr.getD 6 0#64 + _ = _; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    rw [hma] at hine
    xstep 16
    case ht =>
      rename_i hge
      exfalso
      simp only [BitVec.ult, decide_eq_false_iff_not] at hge
      rw [h2, hsi] at hge; exact hge hik
    case hf =>
      rename_i hlt
      xstep 2
      generalize hq : hdr.getD 6 0#64 + s.regs.rsi.toBitVec * 40#64 = ma at hine
      have hre : RdOK ma (8 * e.length) := ro_acc hro hine
      rw [ro_eq hine]
      xstep 6
      have hmi : a.a.p.members[a.a.i] ∈ a.a.p.members := List.getElem_mem hik
      xcallK hfz with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, false, a.lo, a.lim, ⟨(a.a.p.members[a.a.i]).declared⟩⟩ :
          KArgs T.V FzA) (frame := F1)
      case hmem =>
        rw [← ro_eq hine, hdi, ← ro_eq hin]
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs =>
        refine ⟨?_, (hlive.1 _ hmi).2.1⟩
        show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 0)))).toNat = _
        rw [sw32, BitVec.ushiftRight_zero]; exact hd1
      case hrep => exact hrep
      case hn => exact hφ
      case htop => exact hφ
      case hlo => exact hlim
      case hneed =>
        show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
        rw [sub40' (by lia)]; lia
      case hacc => exact hka
      case hxacc => trivial
      case harea =>
        have := harea.below (n := 48) (by lia)
        rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
      case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; rw [sub40' (by lia)]; lia
      case hdf => exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ibC.out_end_of (sig := capsSig FA nd)
          (m := fun x _ => @blockCapsAt RState T.I x.p x.i x.isRec) T hg' ?_ ?_ hkept (end_any' hm' (by xent))))
        · rw [F7.callEntry_r14]; exact h14'
        · rw [F7.callEntry_r15]; exact h15'
      case hret =>
        intro s1 z σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
        have hres1' : (BitVec.setWidth 32 s1.regs.rdx.toBitVec = 0#32 ↔ z.isNever = true) := hres1
        have hw3l : ∀ nz, (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32)) <<< 32 |||
            BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32))) = capsW3 (capsA T a nz) := by
          intro nz
          rw [or_w3]
          simp only [capsW3, capsA, capsV, hik, ↓reduceDIte]
          rw [show BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32) = hi32 hdr 1 from rfl,
            show BitVec.setWidth 32 (e.getD 1 0#64 >>> 32) = hi32 e 1 from rfl, hnp, hx1]
        have hmdl : Mdl T a ⟨σ1, x1, φ1, a.rt, z.isNever, hdr, 0, [], [], 0, 0#64⟩ :=
          ⟨hin, hsh, caps_lt T.I _ _ _ hik hM1, hrep1, IGeom.of_kgeom T hgeo1, hka.of_geom hgeo1, hext1, hφ1, hext1_pk,
            Nat.le_refl _, hroom⟩
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        xrun hk
        case ht =>
          rename_i hz
          have hisN : z.isNever = false := by
            cases hzn : z.isNever
            · rfl
            · exact absurd (hres1'.2 hzn) (by simpa using hz)
          xcut (.all ⟨σ1, x1, φ1, a.rt, z.isNever, hdr, 0, [], [], 0, 0#64⟩)
          · refine ⟨⟨?_, hdi, hsi, ?_, hcx, h14', h15', by first | rfl | exact hdf, hkept, ?_, ?_,
              ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal⟩, hmdl, rfl⟩
            · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
              rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
            · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))).toNat = _
              rw [hr12]; exact hdx
            · rw [← h14']; exact h14
            · rw [← h15']; exact h15
          · rw [hbx, hbp, h12, h13, hw3l z.isNever] at hm
            rw [hisN, show BitVec.ofNat 64 (4 + 131072 * false.toNat) = 4#64 from rfl]
            rw [hisN] at hm
            xsep hm
          · show 7 * MB < 8 * MB; decide
        case h.hf =>
          have hz : BitVec.setWidth 32 s1.regs.rdx.toBitVec = 0#32 := by assumption
          have hisT : z.isNever = true := hres1'.1 hz
          xcut (.all ⟨σ1, x1, φ1, a.rt, z.isNever, hdr, 0, [], [], 0, 0#64⟩)
          · refine ⟨⟨?_, hdi, hsi, ?_, hcx, h14', h15', by first | rfl | exact hdf, hkept, ?_, ?_,
              ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal⟩, hmdl, rfl⟩
            · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
              rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
            · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))).toNat = _
              rw [hr12]; exact hdx
            · rw [← h14']; exact h14
            · rw [← h15']; exact h15
          · rw [hbx, hbp, h12, h13, hw3l z.isNever] at hm
            rw [hisT] at hm ⊢
            rw [show BitVec.ofNat 64 (4 + 131072 * true.toNat) = 131076#64 by decide]
            xsep hm
          · show 7 * MB < 8 * MB; decide
  · xstep 16
    case hf =>
      rename_i hlt
      exfalso; apply hik
      have h1 := hlt
      simp only [BitVec.ult, decide_eq_true_eq] at h1
      rw [← hsi]
      rw [h2] at h1; exact h1
    case ht =>
      rename_i hge
      xcut (.all ⟨a.σ, a.x, a.φ, a.rt, false, hdr, 0, [], [], 0, 0#64⟩)
      · refine ⟨⟨?_, hdi, hsi, ?_, hcx, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal⟩,
          ⟨hin, hsh, caps_ge T.I _ _ _ hik _, hrep, IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩,
            Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩, rfl⟩
        · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
          rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
        · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))).toNat = _
          rw [hr12]; exact hdx
        · rw [← h14']; exact h14
        · rw [← h15']; exact h15
      · have hw3e : BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32)) = capsW3 (capsA T a false) := by
          unfold capsW3 capsA capsV; rw [dite_eq_right hik]
          apply BitVec.eq_of_toNat_eq
          rw [show BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32) = hi32 hdr 1 from rfl, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hnp, BitVec.toNat_ofNat]
          have := hnp ▸ (hi32 hdr 1).isLt
          dsimp only; lia
        rw [hbx, hbp, h12, h13, hdi, hw3e, ← ro_eq hin] at hm
        rw [show BitVec.ofNat 64 (4 + 131072 * false.toNat) = 4#64 from rfl]
        xsep hm
      · show 7 * MB < 8 * MB; decide

set_option maxHeartbeats 4000000 in
theorem r_all_pf {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (hal : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T CapsA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T FA nd a R ra t).Region ((capsC T FA nd).Outcome 0 a R ra t) (.all g) := by
  xenter hk
  obtain ⟨⟨hrsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16⟩,
    ⟨hin, hsh, hmod, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hgrt⟩ := hpre
  obtain ⟨⟨-, -, -, hrep0, hφt, hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hro, -, -⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [hrsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hhl : g.hdr.length = 9 := hsh.1
  have hk0 : (lo32 g.hdr 0).toNat = a.a.p.members.length := hsh.2.1
  have h2 : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0))).toNat = a.a.p.members.length := by
    rw [← hk0, BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  have h2' : (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0)).toNat = a.a.p.members.length := by
    rw [← hk0, BitVec.ushiftRight_zero]
  have hk32 : a.a.p.members.length < 2 ^ 32 := by rw [← hk0]; exact (lo32 g.hdr 0).isLt
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = (a.a.p.members.length + 2) / 2 := ⟨_, rfl⟩
  have hq : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0)) + 2#64) >>> 1 <<< 3 =
      BitVec.ofNat 64 (8 * m1) := by rw [shl_eq, h2', hm1]
  have hrh : RdOK s.regs.rbx.toBitVec (8 * g.hdr.length) := by rw [hbx]; exact ro_acc hro hin
  have hin' : InRO a.a.R s.regs.rbx.toBitVec g.hdr := by rw [hbx]; exact hin
  have hroomA : IbRoomAcc a.S g.rt a.rl := hra.mono hrt hroom.le2
  rw [ro_eq hin']
  xstep 5
  rw [hq]
  refine ConLecheX86.F2.Prove.F11.wpS_callIE _ (F := ?F2) (by xtgt) hal (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl, ⟨8 * m1⟩⟩ : IArgs T AlA)

    ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
    ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => show (BitVec.ofNat 64 (8 * m1)).toNat = 8 * m1; rw [BitVec.toNat_ofNat]; lia
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => trivial
  case harea =>
    have := harea.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    rw [capsC, ibWC_outcome]
    exact ibC.out_end_of T hg' (by rw [F7.callEntry_r14]; exact h14) (by rw [F7.callEntry_r15]; exact h15) hkept
      (end_any' hm' (by xent))
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hkeep
    cases hM1
    delta IAt
    dsimp only
    refine k0_wpure (by xent) ?_
    rintro ⟨hrax1, hrt1'⟩
    have hrax1' : s1.regs.rax.toBitVec = g.rt := hrax1
    have hrt1'' : rt1.toNat = g.rt.toNat + round8 (8 * m1) := hrt1'
    rw [round8_8] at hrt1''
    rw [round8_8]
    refine k0_open (a := g.rt) (n := m1) (by lia) (by xent) ?_
    intro ws hwsl
    have hrl1 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
    have hwr : WrOK s1.regs.rax.toBitVec (8 * ws.length) := by
      rw [hrax1']; intro j hj; exact hroomA.2.2.2 j (by lia)
    have hr : s1.regs.rax.toBitVec.toNat + 8 * ws.length < 2 ^ 64 := by
      rw [hrax1']; have := a.rl.isLt; lia
    rw [← hrax1']
    xrun hk
    rw [hq]
    xrun hk
    ·
      have hz : BitVec.setWidth 64 (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0)) = 0#64 := by assumption
      have hk00 : a.a.p.members.length = 0 := by rw [← h2, hz]; rfl
      have hl2 := k0_len ws ((BitVec.ofNat 64 (8 * m1) - 8#64).toNat / 8)
        (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0))
      have hu2 := k0_u0 ws ((BitVec.ofNat 64 (8 * m1) - 8#64).toNat / 8)
        (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0)) (by lia)
      generalize (ws.set ((BitVec.ofNat 64 (8 * m1) - 8#64).toNat / 8) 0#64).set 0
          (putW ((ws.set ((BitVec.ofNat 64 (8 * m1) - 8#64).toNat / 8) 0#64).getD 0 0#64) 0 Width.W32
            (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0))) = ws2 at hl2 hu2 ⊢
      rw [← ro_eq hin']
      xcut (.alld { g with x := x1, φ := φ1, rt := rt1, aw := ws2 })
      · refine ⟨⟨hrsp, hbx, hbp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
            hal16⟩, ⟨hin, hsh, hmod, hrep1, IGeom.trans T hgeo hgeo1, hka1, hext, Nat.le_trans hφ1 hφ,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk,
            Nat.le_trans hrt hrt1, hroom1⟩, ?_, ?_, ?_⟩
        · show s1.regs.rax.toBitVec = a.rt
          rw [hrax1', hgrt]
        · refine ⟨?_, ?_, ?_⟩
          · rw [hl2, hwsl, hm1, BlockShape.memberNames, List.length_map]
          · rw [hu2, h2', BlockShape.memberNames, List.length_map]
          · intro j hj; exfalso; simp [BlockShape.memberNames, hk00] at hj
        · rw [hl2, hwsl, hrt1'', hgrt]
      · rw [hrax1', hgrt] at hm
        xsep hm
      · show 5 * MB < 7 * MB
        decide
    ·
      have hnz : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0)) == 0#64) = false := by
        assumption
      have hkpos : 0 < a.a.p.members.length := by
        rcases Nat.eq_zero_or_pos a.a.p.members.length with h0 | h0
        · exfalso
          have h00 : BitVec.setWidth 64 (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0)) = 0#64 :=
            BitVec.eq_of_toNat_eq (by rw [h2, h0]; rfl)
          rw [h00] at hnz; exact absurd hnz (by decide)
        · exact h0
      have hl2 := k0_len ws ((BitVec.ofNat 64 (8 * m1) - 8#64).toNat / 8)
        (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0))
      have hu2 := k0_u0 ws ((BitVec.ofNat 64 (8 * m1) - 8#64).toNat / 8)
        (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0)) (by lia)
      generalize (ws.set ((BitVec.ofNat 64 (8 * m1) - 8#64).toNat / 8) 0#64).set 0
          (putW ((ws.set ((BitVec.ofNat 64 (8 * m1) - 8#64).toNat / 8) 0#64).getD 0 0#64) 0 Width.W32
            (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0))) = ws2 at hl2 hu2 ⊢
      rw [← ro_eq hin']
      xcut (.allp { g with x := x1, φ := φ1, rt := rt1, ws := ws2, j := 0 })
      · refine ⟨⟨hrsp, hbx, hbp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
            hal16⟩, ⟨hin, hsh, hmod, hrep1, IGeom.trans T hgeo hgeo1, hka1, hext, Nat.le_trans hφ1 hφ,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk,
            Nat.le_trans hrt hrt1, hroom1⟩, ?_, ?_, ?_, ?_, ?_, hkpos, ?_, ?_, ?_⟩
        · show s1.regs.rax.toBitVec = a.rt
          rw [hrax1', hgrt]
        · rw [hl2, hwsl, hrt1'', hgrt]
        · rw [hl2, hwsl, hm1]
        · rw [hu2, h2']
        · intro l hl; exact absurd hl (Nat.not_lt_zero _)
        · rfl
        · trivial
        · exact h2
      · xsep hm
      · show 6 * MB + (a.a.p.members.length - 0) < 7 * MB
        unfold MB
        lia

end Proof

end ConLecheX86.F2.Prove.F11.G2.Caps
