import ConLecheX86.F2.FlushCone.Cap16.PromoteInst

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Decl (Iface Cells AccD)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs Parts partC StageV)
open ConLecheX86.Cap16.BvarSweep (BvarView BvarOKBelow sweepScr)

namespace ConLecheX86.F2.Prove.Cap16.Part119
open ConLecheX86.F2.Flush.Promote ConLecheX86.F2.Flush.Rehash

open ConLecheX86.Prove.Cap16

variable [XHost] {I : Iface} {F : FlushI I} {W : BvarView I} {RV : RehashView2 I F W} {D : PromoData I}

/-- The scratch-base cell of `M2` is the second cell of `ZoneCells`. -/
theorem scr_cell (S x : BitVec 64) :
    ((S + BitVec.ofNat 64 O_SCR_BASE) ↦₆₄ BitVec.ofNat 64 x.toNat) = ((S + 2048#64) ↦₆₄ x) := by
  have h1 : BitVec.ofNat 64 O_SCR_BASE = 2048#64 := rfl
  have h2 : BitVec.ofNat 64 x.toNat = x := by simp
  rw [h1, h2]

/-- The two stack regions are one. -/
theorem stack_eq (lo : BitVec 64) (t : MachineData) :
    ConLecheX86.Prove.F5c.StackCells lo t.regs.rsp.toBitVec = ConLecheX86.Prove.F9.Decl.StackCells lo t := rfl

/-- A pure fact of the right factor is one of the whole. -/
theorem pureAny_right {A B : SepProp} {φ : Prop} (h : B ⊢ ⌜φ⌝ ∗ anyHeap) : A ∗ B ⊢ ⌜φ⌝ ∗ anyHeap := by
  refine Entails.trans (sepConj_mono_right h) ?_
  rw [sepConj_left_comm]
  exact sepConj_mono_right (entails_anyHeap _)

/-- A pure fact of the left factor is one of the whole. -/
theorem pureAny_left {A B : SepProp} {φ : Prop} (h : A ⊢ ⌜φ⌝ ∗ anyHeap) : A ∗ B ⊢ ⌜φ⌝ ∗ anyHeap := by
  rw [sepConj_comm]
  exact pureAny_right h

/-- **The rest's pure facts, off a memory that holds `P2`**: `VP` is the last cell of what `RV.VT` holds
(`v_vt`, at `P2`'s `Tiled` and `Inv`), the last cell of `M2Cells`. -/
theorem vq_of_sat {promote : I.P.St → I.G → I.P.St → I.G → Prop} (L : PromoLaws F W RV D promote)
    {S B : BitVec 64} {d : DeclImg} {s : I.P.St} {g : I.G} {w : StoreImg2 × GenImg} {Y R : SepProp}
    {m : Mem 64} (h : m ⊨ (P2 F W RV S B d s g w ∗ Y) ∗ R) : D.VQ S B s g := by
  obtain ⟨hT, hI, -, -⟩ := p2_pure h
  have e : (P2 F W RV S B d s g w ∗ Y) ∗ R ⊢ ⌜D.VQ S B s g⌝ ∗ anyHeap := by
    refine pureAny_left (pureAny_left ?_)
    unfold P2
    refine pureAny_right (pureAny_right (pureAny_right (pureAny_right ?_)))
    refine Entails.trans (m2cells_vt (L.v_vt S B s g hT hI)) ?_
    refine pureAny_right (pureAny_right (pureAny_right (pureAny_right (pureAny_right (pureAny_right ?_)))))
    refine pureAny_right (pureAny_right (pureAny_right (pureAny_right (pureAny_right ?_))))
    exact L.vq S B s g
  obtain ⟨_hh, hq, -⟩ := Satisfies.mono e h
  rw [pure_sepConj] at hq
  exact hq.1

def bridgeM2 {Q : Parts I F} (L : PromoLaws F W RV D Q.promote) (hM2 : Q.M2 = M2_2 F W RV)
    (hM3 : Q.M3 = M3 W RV D Q.promote) : BridgeW PV I F Q (StoreImg2 × GenImg) where
  P2 := P2 F W RV
  m2 S B d s g := by rw [hM2]; exact m2_exists S B d s g
  gh y _ w := ghost W RV D y.S y.B y.s y.g w.1 w.2 y.lo
  fr y _ _ := frame D y.S y.B y.d y.s y.g
  pre_split y t w hargs := by
    obtain ⟨hS, hB, -, -⟩ := hargs
    unfold P2
    rw [sepConj_assoc]
    refine Entails.pure_left fun hT => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun hI => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun _ => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun _ => ?_
    refine Entails.trans (sepConj_mono_left (m2cells_vt (L.v_vt y.S y.B y.s y.g hT hI))) ?_
    simp only [capPromoteC2, frame, ZoneCells, ghost, vimg, hS, hB, scr_cell, pv_cells, stack_eq]
    exact Entails.of_eq (by ac_rfl)
  args_ok y t w m R hsat hargs _ := by
    obtain ⟨h1, h2, h3, h4⟩ := p2_pure hsat
    obtain ⟨-, -, hLo, hroom⟩ := hargs
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := L.args y.S y.B y.s y.g w.1 w.2 y.lo h1 h2 h3 h4
    have hst : ConLecheX86.Prove.F5c.StackFit y.lo (D.lim y.S y.B y.s y.g) t.regs.rsp.toBitVec promoNeed := by
      have hl := L.lim_ok y.S y.B y.s y.g y.lo hLo
      have hn : promoNeed + 0 ≤ ConLecheX86.Prove.F9.Decl.room + 16 := by decide
      unfold ConLecheX86.Prove.F5c.StackFit
      exact ⟨hl, by lia⟩
    exact ⟨⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2⟩, a1, a2, a3, a4, a5, a6, a7, hst⟩
  acc_ok y t w m R hsat hargs hacc := by
    obtain ⟨-, -, -, h4⟩ := p2_pure hsat
    obtain ⟨hS, hB, -, -⟩ := hargs
    obtain ⟨hA, hSt⟩ := hacc
    obtain ⟨c1, c2, c3, c4⟩ := L.acc y.S y.B y.d y.s y.g w.1 w.2 h4 hA (vq_of_sat L hsat)
    show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w.1 ∧
      PV.acc t.regs.r14.toBitVec (vimg W y.S y.B y.s y.g w.2) ∧
      EnvAcc (D.e y.S y.B y.s y.g) ∧ StackArea y.lo t.regs.rsp.toBitVec
    rw [hS, hB, pv_acc]
    exact ⟨c1, ⟨c2, c3⟩, c4, hSt⟩
  post_ok y t w m R hsat hargs s := by
    obtain ⟨h1, h2, h3, h4⟩ := p2_pure hsat
    obtain ⟨hS, hB, hLo, -⟩ := hargs
    simp only [capPromoteC2, partC, sepExists_sepConj]
    refine sepExists_elim fun img2 => sepExists_elim fun vi2 => sepExists_elim fun e2 =>
      sepExists_elim fun st2 => sepExists_elim fun rho => sepExists_elim fun sus => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun ⟨hsus, hΦ⟩ => ?_
    have hP : PostPure y.S (ghost W RV D y.S y.B y.s y.g w.1 w.2 y.lo) img2 vi2 e2 st2 rho := by
      rw [hS] at hΦ
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, f1, f2, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29⟩ := hΦ
      exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, f1, f2⟩
    obtain ⟨hp, hlo⟩ := L.step y.S y.B y.s y.g w.1 w.2 y.lo img2 vi2 e2 st2 rho h1 h2 h3 h4 hLo hP
    obtain ⟨p, hpd⟩ : ∃ p, D.after y.S y.B y.s y.g img2 vi2 e2 st2 rho = p := ⟨_, rfl⟩
    rw [hpd] at hp hlo
    refine Entails.trans ?_ (sepExists_intro p)
    rw [pure_sepConj_of_true ⟨hp, hlo⟩, hM3]
    have hE : PostCells y.S y.B (ghost W RV D y.S y.B y.s y.g w.1 w.2 y.lo) img2 vi2 e2 st2 sus ∗
        frame D y.S y.B y.d y.s y.g ⊢ M3 W RV D Q.promote y.S y.B y.d p.1 p.2 := by
      unfold M3
      refine Entails.trans ?_ (sepExists_intro y.s)
      refine Entails.trans ?_ (sepExists_intro y.g)
      refine Entails.trans ?_ (sepExists_intro w.1)
      refine Entails.trans ?_ (sepExists_intro w.2)
      refine Entails.trans ?_ (sepExists_intro y.lo)
      refine Entails.trans ?_ (sepExists_intro img2)
      refine Entails.trans ?_ (sepExists_intro vi2)
      refine Entails.trans ?_ (sepExists_intro e2)
      refine Entails.trans ?_ (sepExists_intro st2)
      refine Entails.trans ?_ (sepExists_intro rho)
      refine Entails.trans ?_ (sepExists_intro sus)
      rw [pure_sepConj_of_true ⟨hp, hpd.symm, h1, h2, h4, hP, vq_of_sat L hsat, hsus⟩]
      exact Entails.refl _
    refine Entails.trans ?_ (sepConj_mono_left hE)
    simp only [PostCells, ghost, hS, hB, stack_eq]
    exact Entails.of_eq (by ac_rfl)

end ConLecheX86.F2.Prove.Cap16.Part119
