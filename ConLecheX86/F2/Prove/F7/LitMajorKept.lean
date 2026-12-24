import ConLecheX86.F2.Prove.F7.LitMajorMeets2
import ConLecheX86.F2.Prove.F7.LitMajorLimb2
import ConLecheX86.F2.Prove.F7.Whnf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Model.M3c (mkNatLitHF2 mkAppHF2)

namespace ConLecheX86.F2.Prove.F7.LitMajor
open ConLecheX86.F2.Prove.F7.LitMajorModel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- con-leche's size of a big number: eight bytes a limb. -/
theorem big_size {v : Nat} (h : 2 ^ 64 ≤ v) : ConLeche.Cached.natSizeBytes v = 8 * limbs v := by
  have h0 : v ≠ 0 := by lia
  show 8 * (v.log2 / 64 + 1) = 8 * (if v = 0 then 0 else Nat.log2 v / 64 + 1)
  rw [ite_cond_eq_false _ _ (eq_false h0)]

/-- The size test: `8 k` bytes are at most con-leche's bound. -/
theorem keeps_iff {v : Nat} {σ : RState} (hbig : 2 ^ 64 ≤ v) (hk : limbs v < 2 ^ 32) (hmax : σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault) :
    KeepsLong v σ ↔ BitVec.ult 134217728#64 (BitVec.ofNat 64 (limbs v) <<< 3) = false := by
  unfold KeepsLong
  rw [big_size hbig, hmax, show ConLeche.Cached.maxNatSizeDefault = 134217728 from rfl]
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  constructor
  · intro h; lia
  · intro h; exact ⟨hbig, by lia⟩

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
theorem r_kept {k : Nat} (hk : XInfixAt code k) (n : Nat) {na np : Nat} (hna : na + 32 ≤ cStackSlack) (hnp : np + 32 ≤ cStackSlack) (L : Lim2)
    (happ : (mkAppK V na).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hput : (ConLecheX86.F2.Prove.F7.Whnf.putC V (fun fe e => putUMF2 L fe e .whnf) np).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hMax : ∀ {fe : EnvV} {x : KImg V} {σ : RState}, KRep V fe x σ → σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault) (hS : NatSlotRuns V)
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (g : SG V) (v : Nat) :
    (cuts V K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.litMajorC V K n).Outcome 0 x R ra t) (.kept g v) := by
  xenter hk
  obtain ⟨hQ, ⟨hdf, hkept, h13, h14, h15⟩, ⟨hS14, hS15, hal, hφn, hφt, hlim, hacc, harea, hge, hi32⟩,
    hrax, hlive, hrep, hG, hX, hΦ, hX_pk, hbx, h12, hv, hbig, hcont⟩ := hpre
  replace hi32 : @LT.lt Nat _ x.a.i (2 ^ 32) := hi32
  have hSl := hS x.fe g.σ.store g.x.img g.x.hs hrep.1 hrep.2.2.2.1
  have hhs : g.x.hs = x.x.hs := hG.2.2.2.1
  have hl32 : g.l < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
  have e14 : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS14
  have e15 : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hS15
  have hT := t.regs.rsp.toBitVec.isLt
  have hsl : cStackSlack = 331776 := rfl
  have hTs : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hQ]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlen4 : g.x.hs.length = 4096 := hSl.1
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hQ]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hr71 : RdOK (s.regs.r14.toBitVec + 8476#64) 4 := by
    have hH : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * g.x.hs.length) := by
      rw [e14, hhs]; exact hacc.2.2.2.1
    exact RdOK.within hH (by
      rw [show s.regs.r14.toBitVec + 8476#64 - (s.regs.r14.toBitVec + 8192#64) = 284#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hlen4]
      decide)
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec from hQ.symm] at hsr hsw
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  simp only [KCells, StoreCells2]
  rw [← e15, ← e14, ConLecheX86.Prove.Store.words32_cell (s.regs.r14.toBitVec + 8192#64) g.x.hs 71 (by lia),
    show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 71) = s.regs.r14.toBitVec + 8476#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xrun hk
  xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le V happ (Nat.le_refl _)) with
    (⟨x.S, x.B, x.fe, g.x, g.σ, g.φ, x.e, x.lo, x.lim, ⟨(x.x.hs.getD 71 0#32).toNat, g.l⟩⟩ : KArgs V HH)
    (frame := FA)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
    rw [← e15, ← e14, ConLecheX86.Prove.Store.words32_cell (s.regs.r14.toBitVec + 8192#64) g.x.hs 71 (by lia),
      show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 71) + 4#64 = s.regs.r14.toBitVec + 8480#64 by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 71) = s.regs.r14.toBitVec + 8476#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show (71 : Nat) + 1 = 72 from rfl]
    xent
  case h14 => exact e14
  case h15 => exact e15
  case hregs =>
    refine ⟨?_, zx32 hrax hl32, ?_, hlive⟩
    · show (BitVec.setWidth 64 (g.x.hs.getD 71 0#32)).toNat = _
      rw [hhs, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.x.hs.getD 71 0#32).isLt; lia)]
    · have := hSl.2.2.2; rw [hhs] at this; exact this
  case hrep => exact hrep
  case hn => exact Nat.le_trans hΦ hφt
  case htop => exact Nat.le_trans hΦ hφt
  case hlo => exact hlim
  case hneed => show x.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xabsorb2 hm')))
  case hret =>
    intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    have ha2 : mkAppHF2 (x.x.hs.getD 71 0#32).toNat g.l g.σ = .ok (v2, σ2) := hm2
    have hG2 : KGeom V x.x x2 := hG.trans hgeo2
    have hX2 : x.σ.store.Ext σ2.store := hX.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk)
    have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ
    obtain ⟨hno, hyes⟩ := hcont v2 σ2 ha2
    have hv2 : σ2.store.viewE? x.a.i = some (.natLit v) := hX2.viewE? hv
    obtain ⟨-, hw4, -, -⟩ := big_facts hrep2.1 (V.payload hrep2.2.1) hv2 hbig
    have hspan := big_span hrep2.1 hv2 hbig
    have hlen2 := hrep2.1.arena.len
    have h1 := hrep2.1.wf2.top_le
    have h2 := hrep2.1.wf2.cap_le
    have hB : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := e15 ▸ (hacc.of_geom hG2).1.2.1
    have hq7 : s.regs.r12.toBitVec.toNat + 3 < x2.img.us.length := by rw [h12]; lia
    have hkeep := keeps_iff hbig (show limbs v < 2 ^ 32 by lia) (hMax hrep2)
    have hr2 : s2.regs.rax.toBitVec.toNat = v2 := hres2.1
    have hv32 : v2 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hres2.2
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
    rw [← e15, ← e14]
    xstep 1
    rw [h12, show x.a.i + 6 + 2 = x.a.i + 8 from rfl, hw4]
    xrun hk
    ·
      rename_i hc
      have hkp : KeepsLong v σ2 := hkeep.2 hc
      xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le V hput (Nat.le_refl _)) with
        (⟨x.S, x.B, x.fe, x2, σ2, φ2, x.e, x.lo, x.lim, ⟨v2, x.a.i⟩⟩ : KArgs V ConLecheX86.Prove.F7.Whnf.HV) (frame := FP)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
        rw [← e15, ← e14]
        xent
      case h14 => exact e14
      case h15 => exact e15
      case hregs => exact ⟨zx32 hr2 hv32, rfl, zx32 hbx hi32, hres2.2, show (σ2.store.viewE? x.a.i).isSome = true by rw [hv2]; rfl⟩
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hΦ2 hφt
      case htop => exact Nat.le_trans hΦ2 hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc.of_geom hG2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal0
      case hdf => first | rfl | assumption
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xabsorb2 hm')))
      case hret =>
        intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        have hp3 : putUMF2 L x.fe x.e .whnf v2 x.a.i σ2 = .ok ((), σ3) := hm3
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        xrun hk
        xend
        rw [hQ, show t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show t.regs.rsp.toBitVec - 24#64 + 16#64 = t.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show t.regs.rsp.toBitVec - 24#64 + 24#64 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
        exact ret3 V K v2 σ3 x3 φ3 (s := t) (w1 := t.regs.r12.toBitVec) (w2 := t.regs.rbp.toBitVec)
          (w3 := t.regs.rbx.toBitVec) rfl (by lia)
          (by show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64; rw [hQ]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
          (by first | rfl | assumption) ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept
          ⟨hyes L σ3 hkp hp3, ⟨zx32 hr2 hv32, hres2.2.ext hext3⟩, hrep3, hG2.trans hgeo3, hX2.trans hext3, Nat.le_trans hφ3 hΦ2,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk⟩ hm
    ·
      rename_i hc
      have hkn : ¬ KeepsLong v σ2 := fun h => by rw [hkeep.1 h] at hc; exact Bool.noConfusion hc
      xend
      rw [hQ, show t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show t.regs.rsp.toBitVec - 24#64 + 16#64 = t.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show t.regs.rsp.toBitVec - 24#64 + 24#64 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
      refine ret3 V K v2 σ2 x2 φ2 (s := t) (w1 := t.regs.r12.toBitVec) (w2 := t.regs.rbp.toBitVec)
        (w3 := t.regs.rbx.toBitVec) rfl (by lia)
        (by show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64; rw [hQ]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        (by first | rfl | assumption) ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept
        ⟨hno hkn, ⟨hres2.1, hres2.2⟩, hrep2, hG2, hX2, hΦ2, hX2_pk⟩ ?_
      simp only [KCells, StoreCells2]
      rw [← e15, ← e14]
      xsep hm

end Region

end ConLecheX86.F2.Prove.F7.LitMajor
