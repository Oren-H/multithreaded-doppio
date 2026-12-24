import ConLecheX86.F2.Prove.F7.Moved.WalkA
import ConLecheX86.F2.Prove.F7.Infer.BindOut
import ConLecheX86.F2.Prove.F7.Infer.LetIO

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KSig KnotWords HHN resH)
open ConLecheX86.F2.Prove.F11.MovedRun (setAt backTo)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (live_facts)

namespace ConLecheX86.F2.Prove.F7.Moved
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- The text from the place of `x` on. -/
def b_sides : Program := ⸨prog|
  movl 20(%r15,%r8,4), %r12d
  shlq $32, %r12
  orq %rsi, %r12
  movl %ebx, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  movl $1, %edx
  callq ctx_close
  movl %eax, %edi
  movl %r12d, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %ebx
  movl %ebp, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  movl $1, %edx
  callq ctx_close
  movl %eax, %edi
  movl %r12d, %esi
  xorl %edx, %edx
  callq inst1_m
  shlq $32, %rax
  orq %rbx, %rax⸩

variable [XHost] {W : KView} {hs : W.Stk} (hc : W.CtxR hs) {k : Nat} (hk : XInfixAt moveCode k) (nm : Nat) (y : KArgs (KView.withEnv W) MA) (R : SepProp) (ra : Int64) (t : MachineData)

structure Go (m : MqAsk) (w : HmWords) : Prop where
  run : mqMoveH y.a.d y.a.a y.a.b y.σ = .ok (some m, setW y.σ w)
  at_x : y.σ.opened[m.p]? = some m.x
  x0 : m.x ≠ 0
  live : LiveE y.σ.store m.x'

/-- Two handles in one word: the place above, the node below. -/
theorem two_in {u v : BitVec 64} {p x : Nat} (hu : u.toNat = p) (hp : p < 2 ^ 32) (hv : v.toNat = x) (hx : x < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (u <<< 32 ||| v))).toNat = x ∧ ((u <<< 32 ||| v) >>> 32).toNat = p := by
  have h1 : (u <<< 32 ||| v).toNat = p * 2 ^ 32 + x := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hu, hv, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by lia), Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx]
  constructor
  · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h1]; lia
  · rw [BitVec.toNat_ushiftRight, h1, Nat.shiftRight_eq_div_pow]; lia

/-- The two new sides in one word. -/
theorem two_pack {u v : BitVec 64} {p x : Nat} (hu : u.toNat = p) (hp : p < 2 ^ 32) (hv : v.toNat = x) (hx : x < 2 ^ 32) : u <<< 32 ||| v = pack x p := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hu, hv, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by lia), Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx]
  unfold pack
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia

/-- The place `x` out of a side, and `x'` in. -/
theorem put_run {p : Nat} {x x' e r v : Handle} {σ σ1 σ2 : RState} (h1 : clF2 p [x] e σ = .ok (r, σ1)) (h2 : Red.inst1F2 r x' 0 σ1 = .ok (v, σ2)) : mqPutHF2 p x x' e σ = .ok (v, σ2) := by
  unfold mqPutHF2
  rw [ConLecheX86.Prove.F7.RM.bind_ok (show closeHF2 p [x] e 0 σ = .ok (r, σ1) from h1)]
  exact h2

include hk

set_option maxHeartbeats 8000000 in
/-- **The two new sides**: from the place of `x` on, to the return. -/
theorem sides {nc ni : Nat} (hcl : (ctxCloseC (KView.withEnv W) nc).Meets 0 (Kraken.Labels.label! "ctx_close")) (hin : (inst1K (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hcf : CtxFree (KView.withEnv W)) (hnc : nc + 40 ≤ nm) (hni : ni + 40 ≤ nm) (he : Ent y t nm) {m : MqAsk} {p : BitVec 32} {g c : BitVec 64} (hG : Go y m (mqw y.σ.hm.w p g c))
    {s : MachineData} (hr : TryR y t s) (h8 : s.regs.r8.toBitVec.toNat = m.x) (hsi : s.regs.rsi.toBitVec.toNat = m.x') :
    wpS b_sides (fun s' => Runs (Host.addrOf (k + b_move.length + b_move_look.length)) s' ((moveCuts hc y R ra t nm).Tgt (Out nm y R ra t) 60))
      (fun a s' => Runs a s' ((moveCuts hc y R ra t nm).Tgt (Out nm y R ra t) 60)) s (SepProp.Satisfies (TryM hc y R ra t p g c)) := by
  obtain ⟨⟨h14', h15', ⟨ha, hb, hd, hla, hlb⟩, hrep, hφn, hφt, hslack, hneed⟩, ⟨hacc, -, harea⟩, hal⟩ := id he
  obtain ⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept⟩ := hr
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact h14'
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact h15'
  have hkept' := hkept
  have hwf := hrep.1.wf
  have hrl := t.regs.rsp.toBitVec.isLt
  have hneed' : y.lo.toNat + nm ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hal' : (t.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by rw [← hsp, hspn]; lia
  have harea' : StackArea y.lo (t.regs.rsp.toBitVec - 24#64 - 8#64) := by
    have h1 := StackArea.below (r := t.regs.rsp.toBitVec) (n := 32) harea (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = t.regs.rsp.toBitVec - 24#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
  have hB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [hBs]; exact hacc.1.2.1
  have hT := hc.tab hrep.2.2.2.2
  have hplace := hc.places hrep.2.2.2.2 m.p m.x hG.at_x hG.x0
  have hple : m.p < 2 ^ 32 := by
    have h1 := (List.getElem?_eq_some_iff.mp hG.at_x).1
    have := hT.le; lia
  obtain ⟨TX, hvX⟩ := hT.name m.p m.x hG.at_x hG.x0
  have hsX := (ConLecheX86.F2.Prove.F11.viewE_span hrep.1.wf2 hrep.1.arena hvX).2
  have hsX6 : s.regs.r8.toBitVec.toNat + 6 ≤ y.x.img.us.length := by rw [h8]; exact hsX
  obtain ⟨-, -, hlen32, -, -⟩ := live_facts hrep.1 hla
  have ha32 : y.a.a < 2 ^ 32 := hla.lt32 hwf
  have hb32 : y.a.b < 2 ^ 32 := hlb.lt32 hwf
  have hx32 : m.x' < 2 ^ 32 := hG.live.lt32 hwf
  obtain ⟨r12, hr12⟩ : ∃ r12, BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 5) 0#32) <<< 32 ||| s.regs.rsi.toBitVec = r12 := ⟨_, rfl⟩
  have h12 := two_in (p := m.p) (x := m.x') (u := BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 5) 0#32)) (v := s.regs.rsi.toBitVec)
    (by rw [BitVec.toNat_setWidth, h8, hplace]; lia) hple hsi hx32
  rw [hr12] at h12
  obtain ⟨h12x, h12p⟩ := h12
  obtain ⟨w, hw⟩ : ∃ w, mqw y.σ.hm.w p g c = w := ⟨_, rfl⟩
  have hwx : mqw (hs.sws y.x) p g c = w := by rw [← hw, ← hs.krep_sw hrep]
  have hrun := hG.run
  rw [hw] at hrun
  have hrep0 : KRep (KView.withEnv W) y.fe (hs.setSws y.x w) (setW y.σ w) := hs.krep_setSws w hrep
  have hgeo0 : KGeom (KView.withEnv W) y.x (hs.setSws y.x w) := hs.kgeom_setSws w (KGeom.refl _)
  obtain ⟨σ0, hσ0⟩ : ∃ σ0, setAt m.q m.x' (setW y.σ w) = σ0 := ⟨_, rfl⟩
  have hrepA : KRep (KView.withEnv W) y.fe (hs.setSws y.x w) σ0 := by rw [← hσ0]; exact hcf.rep _ hrep0
  have hextA : ExtC y.σ.store σ0.store := by rw [← hσ0]; exact (ExtC.refl y.σ.store).withCtx _
  have hopA : σ0.opened = y.σ.opened := by rw [← hσ0]; rfl
  have hnest0 : NestAt σ0 m.p [m.x] := by
    rw [← hσ0]
    have h1 := nest_one hT (hc.low hrep.2.2.2.2) hG.at_x hG.x0
    exact ⟨h1.bnd, h1.pos, h1.near, h1.far, h1.low⟩
  have nestS : ∀ {σ : RState} {st : Store}, σ = { σ0 with store := st } → NestAt σ m.p [m.x] := fun {σ st} e => by
    rw [e]
    exact ⟨hnest0.bnd, hnest0.pos, hnest0.near, fun i v h hf => by
      exfalso
      have h1 := (List.getElem?_eq_some_iff.mp h).1
      have h2 : i = 0 := Nat.lt_one_iff.1 h1
      have h3 := (List.getElem?_eq_some_iff.mp hG.at_x).1
      have := hT.le; lia, hnest0.low⟩
  simp only [TryM]
  unfold cellsM
  rw [← hBs]
  xstep 1
  rw [hBs]
  refine X86WP.wpS_conseq (M' := SepProp.Satisfies (TryM hc y R ra t p g c)) (fun m hm => by simp only [TryM, cellsM]; xsep hm) ?_
  simp only [TryM]
  rw [← mcells hc, hwx]
  xrun hk
  rw [hr12]
  xcallKF2 hcl with ({ y with x := hs.setSws y.x w, σ := σ0, φ := y.φ, a := (⟨y.a.a, m.p, [m.x]⟩ : CA) } : KArgs (KView.withEnv W) CA) (frame := F1)
  case hxi => trivial
  case hxf => exact hnest0
  case hmem =>
    simp only [KAt]
    rw [hsp]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨ConLecheX86.Prove.F7.zx32 hbx ha32, h12p, rfl, ConLecheX86.F2.Prove.F7.LiveE.extC hla hextA⟩
  case hrep => exact hrepA
  case hn => exact Nat.le_trans (Nat.le_refl _) hφt
  case htop => exact Nat.le_trans (Nat.le_refl _) hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hacc.of_geom hgeo0
  case hxacc => trivial
  case harea => rw [hsp]; exact harea'
  case hal => rw [hsp]; exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' h14 h15 hkept' (ConLecheX86.F2.Prove.F7.Infer.Body.Bind.bend_any hm' (by xent))))
  case hret =>
  intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
  dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
  obtain ⟨hr1, hl1⟩ := hres1
  replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
  have hv1 : v1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
  simp only [KAt]
  rw [hsp]
  xrun hk
  xcallK hin with ({ y with x := x1, σ := σ1, φ := φ1, a := (⟨v1, m.x', 0⟩ : HHN) } : KArgs (KView.withEnv W) HHN) (frame := F2)
  case hmem =>
    simp only [KAt]
    rw [hsp]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨ConLecheX86.Prove.F7.zx32 hr1 hv1, h12x, rfl, hl1, (ConLecheX86.F2.Prove.F7.LiveE.extC hG.live hextA).ext hext1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 hφt
  case htop => exact Nat.le_trans hφ1 hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + ni + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hacc.of_geom (hgeo0.trans hgeo1)
  case hxacc => trivial
  case harea => rw [hsp]; exact harea'
  case hal => rw [hsp]; exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' h14 h15 hkept' (ConLecheX86.F2.Prove.F7.Infer.Body.Bind.bend_any hm' (by xent))))
  case hret =>
  intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
  dsimp only at hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
  obtain ⟨hr2, hl2⟩ := hres2
  replace hr2 : s2.regs.rax.toBitVec.toNat = v2 := hr2
  have hv2 : v2 < 2 ^ 32 := hl2.lt32 hrep2.1.wf
  simp only [KAt]
  rw [hsp]
  xrun hk
  obtain ⟨st1, -, hst1⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Out.close_store hm1
  obtain ⟨st2, hst2⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.LetIO.inst1_store hm2
  have hst2' : σ2 = { σ0 with store := st2 } := by rw [hst2, hst1]
  xcallKF2 hcl with ({ y with x := x2, σ := σ2, φ := φ2, a := (⟨y.a.b, m.p, [m.x]⟩ : CA) } : KArgs (KView.withEnv W) CA) (frame := F3)
  case hxi => trivial
  case hxf => exact nestS hst2'
  case hmem =>
    simp only [KAt]
    rw [hsp]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨ConLecheX86.Prove.F7.zx32 hbp hb32, h12p, rfl, ((ConLecheX86.F2.Prove.F7.LiveE.extC hlb hextA).ext hext1).ext hext2⟩
  case hrep => exact hrep2
  case hn => exact Nat.le_trans (Nat.le_trans hφ2 hφ1) hφt
  case htop => exact Nat.le_trans (Nat.le_trans hφ2 hφ1) hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hacc.of_geom ((hgeo0.trans hgeo1).trans hgeo2)
  case hxacc => trivial
  case harea => rw [hsp]; exact harea'
  case hal => rw [hsp]; exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' h14 h15 hkept' (ConLecheX86.F2.Prove.F7.Infer.Body.Bind.bend_any hm' (by xent))))
  case hret =>
  intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hpk3
  dsimp only at hm3 hres3 hrep3 hgeo3 hext3 hφ3 hpk3
  obtain ⟨hr3, hl3⟩ := hres3
  replace hr3 : s3.regs.rax.toBitVec.toNat = v3 := hr3
  have hv3 : v3 < 2 ^ 32 := hl3.lt32 hrep3.1.wf
  simp only [KAt]
  rw [hsp]
  xrun hk
  xcallK hin with ({ y with x := x3, σ := σ3, φ := φ3, a := (⟨v3, m.x', 0⟩ : HHN) } : KArgs (KView.withEnv W) HHN) (frame := F4)
  case hmem =>
    simp only [KAt]
    rw [hsp]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨ConLecheX86.Prove.F7.zx32 hr3 hv3, h12x, rfl, hl3, (((ConLecheX86.F2.Prove.F7.LiveE.extC hG.live hextA).ext hext1).ext hext2).ext hext3⟩
  case hrep => exact hrep3
  case hn => exact Nat.le_trans (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1)) hφt
  case htop => exact Nat.le_trans (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1)) hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + ni + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hacc.of_geom (((hgeo0.trans hgeo1).trans hgeo2).trans hgeo3)
  case hxacc => trivial
  case harea => rw [hsp]; exact harea'
  case hal => rw [hsp]; exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' h14 h15 hkept' (ConLecheX86.F2.Prove.F7.Infer.Body.Bind.bend_any hm' (by xent))))
  case hret =>
  intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hpk4
  dsimp only at hm4 hres4 hrep4 hgeo4 hext4 hφ4 hpk4
  obtain ⟨hr4, hl4⟩ := hres4
  replace hr4 : s4.regs.rax.toBitVec.toNat = v4 := hr4
  have hv4 : v4 < 2 ^ 32 := hl4.lt32 hrep4.1.wf
  simp only [KAt]
  rw [hsp]
  xrun hk
  have hside : mqSidesHF2 m y.a.a y.a.b σ0 = .ok ((v2, v4), σ4) := by
    unfold mqSidesHF2
    rw [ConLecheX86.Prove.F7.RM.bind_ok (put_run hm1 hm2), ConLecheX86.Prove.F7.RM.bind_ok (put_run hm3 hm4)]
    rfl
  have hfin : mqRun y.a y.σ = .ok (some (v2, v4), backTo (setW y.σ w) σ4) := by
    unfold mqRun
    rw [ConLecheX86.Prove.F7.RM.bind_ok hrun]
    show (withSet m.q m.x' (mqSidesHF2 m y.a.a y.a.b) >>= _) (setW y.σ w) = _
    rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.F2.Prove.F11.MovedRun.withSet_of (by rw [hσ0]; exact hside))]
    rfl
  have hX3 : ExtC y.σ.store σ3.store := ((hextA.snoc hext1).snoc hext2).snoc hext3
  have hX4 : ExtC y.σ.store σ4.store := hX3.snoc hext4
  have hpkA : KPadsKept y.σ.store σ0.store y.x.img (hs.setSws y.x w).img := fun _ _ _ => rfl
  have hpk : KPadsKept y.σ.store σ4.store y.x.img x4.img :=
    KPadsKept.transC hX3 (.of_ext hext4) (KPadsKept.transC ((hextA.snoc hext1).snoc hext2) (.of_ext hext3) (KPadsKept.transC (hextA.snoc hext1) (.of_ext hext2)
      (KPadsKept.transC hextA (.of_ext hext1) hpkA hpk1) hpk2) hpk3) hpk4
  have hlv2 : LiveE σ4.store v2 := (hl2.ext hext3).ext hext4
  xcut (.ret (some (v2, v4)) (backTo (setW y.σ w) σ4) x4 φ4)
  case pre =>
    exact ⟨⟨hsp, h13, h14, h15, rfl, hkept⟩, he, hfin, ⟨two_pack hr4 hv4 (ConLecheX86.Prove.F7.zx32 hr2 hv2) hv2, hlv2, hl4⟩, hcf.rep _ hrep4,
      (((hgeo0.trans hgeo1).trans hgeo2).trans hgeo3).trans hgeo4, hX4.back, Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1)), hpk⟩
  case mem => exact hm

end ConLecheX86.F2.Prove.F7.Moved
