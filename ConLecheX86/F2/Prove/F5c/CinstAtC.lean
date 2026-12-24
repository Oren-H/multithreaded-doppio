import ConLecheX86.Hand.Lx.CtAtX

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc FuelCell CRecAt CRecOK)
open ConLecheX86.F2.Prove.F5c ConLecheX86.F2.Prove.F5c.CtAt
open ConLecheX86.Hand.Lx
open ConLecheX86.Hand.Lx.CtAtX

namespace ConLecheX86.F2.Prove.F5c.CtAt.Cinst
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c

/-- The ghost values of a call: `const_val_at`'s and the term `tm`. -/
structure CiArgsX (V : Tables2) extends CtArgsX V where
  tm : Nat

def CinstPost {V : Tables2} (x : CiArgsX V) (S : BitVec 64) (rax : Nat) (st' : Store) (img' : StoreImg2) (vi' : V.Img)
    (ws' : List (BitVec 64)) (gen' : BitVec 32) (f' : Nat) : Prop :=
  f' ≤ x.f ∧ ws'.length = aWords ∧ StampsLe gen' ws' ∧
  ∃ (c : CInfoH) (usL : List Handle), x.env.findV x.st x.n = some c ∧ x.st.viewLs? x.us = some usL ∧
    instLPWTF2 memoAlways x.st c.cv.lps usL x.tm = some (rax, st') ∧ 0 < rax ∧ rax < 2 ^ 32 ∧
    StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc S vi' ∧ StoreStep2 x.st st' x.img img'

variable [XHost]

/-- **`const_inst_at`** with LX. -/
def cinstAtCX (V : Tables2) : Contract (CiArgsX V) where
  pre x t := CtMemX x.toCtArgsX t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.f x.gen x.ws x.lxws
  args x t := CtPreX x.toCtArgsX ∧ t.regs.rdi.toBitVec.toNat = x.k ∧ t.regs.rsi.toBitVec.toNat = x.tm ∧
    (x.st.decodeE x.tm).isSome ∧ StackFit x.lo x.lim t.regs.rsp.toBitVec 80
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
    ∃∗ gen' : BitVec 32, ∃∗ f' : Nat, ∃∗ lxws' : List (BitVec 64),
    ⌜CinstPost x t.regs.r14.toBitVec s.regs.rax.toBitVec.toNat st' img' vi' ws' gen' f' ∧ LxN x.toCtArgsX st' lxws'⌝ ∗
    CtMemX x.toCtArgsX t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' f' gen' ws' lxws'
  ends _ t a s := GiveUpAt t a s
  acc x t := CtAccX x.toCtArgsX t

/-! ## The outcomes -/

theorem ci_ret {V : Tables2} {x : CiArgsX V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (ws' : List (BitVec 64)) (gen' : BitVec 32) (f' : Nat)
    (lxws' : List (BitVec 64)) (a b : BitVec 64) (XW rest : SepProp)
    (hfit : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hsplit : EnvCells t.regs.r14.toBitVec x.e =
      XW ∗ (((t.regs.r14.toBitVec + 536#64) ↦₆₄ BitVec.ofNat 64 x.e.n) ∗ rest))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : CinstPost x t.regs.r14.toBitVec st.regs.rax.toBitVec.toNat st' img' vi' ws' gen' f')
    (hlx : LxN x.toCtArgsX st' lxws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        (XW ∗ (((t.regs.r14.toBitVec + 536#64) ↦₆₄ BitVec.ofNat 64 x.e.n) ∗ rest)) ∗ FuelCell t.regs.r14.toBitVec f' ∗
        ((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lit) ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec gen' x.wbase ws' ∗
        (StackCells x.lo (t.regs.rsp.toBitVec - 32#64) ∗ (memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
          (memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ a) ∗
            ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ b)))))) ∗ (LxCells t.regs.r14.toBitVec x.lxb lxws' ∗ R))) :
    (cinstAtCX V).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj]
  rw [← hsplit] at hm
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) ?_) hm
  rw [← sepConj_assoc]
  refine sepConj_mono_left ?_
  refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right ws' (Entails.sepExists_right gen' (Entails.sepExists_right f'
      (Entails.sepExists_right lxws' (SepProp.pure_intro ⟨hres, hlx⟩ |> fun h => Entails.trans ?_ h)))))))
  rw [CtMemX, Facts.ctMem_eq]
  exact sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (Facts.stack_close hfit a b))))))))

/-- A give-up: the `ends` outcome. -/
theorem ci_exh {V : Tables2} {x : CiArgsX V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : ConLecheX86.Prove.Exit.GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (cinstAtCX V).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, hm⟩

end ConLecheX86.F2.Prove.F5c.CtAt.Cinst
