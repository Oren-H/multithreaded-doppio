import ConLecheX86.Hand.Prove.Lpu2.TopSpec
import ConLecheX86.Hand.Prove.Lpu2.TopMem
import ConLecheX86.Hand.Prove.Lpu.Call
import ConLecheX86.Hand.Prove.Lpu.SubsetC
import ConLecheX86.Hand.Prove.Lpu2.Call
import ConLecheX86.Hand.Prove.Lpu2.SubsetC
import ConLecheX86.Hand.Prove.Lpu2.TopCode
import ConLecheX86.Hand.Lp.Used2Grow
import ConLecheX86.F2.Prove.F9.LpCall
import ConLecheX86.F2.Prove.F9.LpOut
import ConLecheX86.Prove.F9.LpModel
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)
open ConLecheX86.Prove.F9.Lp (PsOK names lpKind LpP LpKind lpAns)
open ConLecheX86.F2.Prove.F9.Lp (NArgs NCells allLPN lpGoC LpCells LArgs wpS_callLp)
open ConLecheX86.Hand.Lp (usedN usedN_spec allLP_of_usedN LpInvU DictOK Claim Claim2 LpInv2)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells UArgsOK UPost lpuSetC tOff tWords wpS_callU)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv TCells)
open ConLecheX86.Hand.Prove.Lpu2.Top (RInv2 afterCall_noMem_rax afterCall_noMem_rdx anyAbs split3 go_mem ret_mem split_call split_call0 padW ret_cells)

namespace ConLecheX86.Hand.Prove.Lpu2.Ask

/-! ## The contract -/

/-- The ghost values of a call: `allLPN`'s, the first dictionary `D` (words `dw`) with its table `ws`, and the second
dictionary `D2` (words `dw2`) with the side table `ws2`. -/
structure AArgs where
  n : NArgs
  D : List Handle
  dw : List (BitVec 32)
  ws : List (BitVec 64)
  D2 : List Handle
  dw2 : List (BitVec 32)
  ws2 : List (BitVec 64)

def ACells (x : NArgs) (S B L : BitVec 64) (gen : BitVec 32) (aws : List (BitVec 64)) (D : List Handle)
    (dw : List (BitVec 32)) (ws : List (BitVec 64)) (D2 : List Handle) (dw2 : List (BitVec 32))
    (ws2 : List (BitVec 64)) (rsp : BitVec 64) : SepProp :=
  TCells x S B L gen aws D dw ws rsp ∗ R2Cells (S + rOff) D2 dw2 ws2

variable [XHost]

def askC : Contract AArgs where
  pre x t := ACells x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec x.n.gen x.n.aws x.D x.dw x.ws
    x.D2 x.dw2 x.ws2 t.regs.rsp.toBitVec
  args x t := allLPN.args x.n t ∧ RInv x.n.st x.D x.dw x.ws ∧
    (t.regs.r14.toBitVec + rOff).toNat + tOff.toNat + 8 * tWords ≤ 2 ^ 64 ∧
    RInv2 x.n.st x.D x.D2 x.dw2 x.ws2 ∧ (t.regs.r14.toBitVec + rOff).toNat + sOff.toNat + 8 * sWords ≤ 2 ^ 64 ∧
    x.n.lo.toNat + 48 ≤ x.n.lim.toNat
  post x t _ := ∃∗ gen' : BitVec 32, ∃∗ aws' : List (BitVec 64), ∃∗ D' : List Handle,
    ∃∗ dw' : List (BitVec 32), ∃∗ ws' : List (BitVec 64), ∃∗ D2' : List Handle, ∃∗ dw2' : List (BitVec 32),
    ∃∗ ws2' : List (BitVec 64),
    ⌜(aws'.length = aWords ∧ StampsLe gen' aws' ∧ ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.n.gen x.n.aws gen' aws') ∧
      x.D <+: D' ∧ x.D2 <+: D2' ∧ RInv x.n.st D' dw' ws' ∧ RInv2 x.n.st D' D2' dw2' ws2'⌝ ∗
    ACells x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec gen' aws' D' dw' ws' D2' dw2' ws2'
      t.regs.rsp.toBitVec
  res x t s := allLPN.res x.n t s
  ends x t a s := allLPN.ends x.n t a s
  acc x t := allLPN.acc x.n t ∧ WrOK (t.regs.r14.toBitVec + rOff) 260 ∧
    WrOK (t.regs.r14.toBitVec + rOff + tOff) (8 * tWords) ∧ WrOK (t.regs.r14.toBitVec + rOff + d2Off) 260 ∧
    WrOK (t.regs.r14.toBitVec + rOff + sOff) (8 * sWords)

/-! ## The return -/

theorem ask_post_intro {x : AArgs} {t : MachineData} (gen' : BitVec 32) (aws' : List (BitVec 64))
    (D' : List Handle) (dw' : List (BitVec 32)) (ws' : List (BitVec 64)) (D2' : List Handle)
    (dw2' : List (BitVec 32)) (ws2' : List (BitVec 64))
    (hφ : aws'.length = aWords ∧ StampsLe gen' aws' ∧
      ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.n.gen x.n.aws gen' aws')
    (hD : x.D <+: D') (hD2 : x.D2 <+: D2') (hR : RInv x.n.st D' dw' ws') (hR2 : RInv2 x.n.st D' D2' dw2' ws2') :
    (NCells x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec gen' aws' t.regs.rsp.toBitVec ∗
      RCells (t.regs.r14.toBitVec + rOff) D' dw' ws') ∗ R2Cells (t.regs.r14.toBitVec + rOff) D2' dw2' ws2' ⊢
      askC.post x t t :=
  fun h hp => ⟨gen', aws', D', dw', ws', D2', dw2', ws2', (pure_intro ⟨hφ, hD, hD2, hR, hR2⟩) h hp⟩

/-- **A return of `all_lparams_defined`**: what the outcome asks, from the cells at the return. -/
theorem ask_ret {x : AArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (gen' : BitVec 32)
    (aws' : List (BitVec 64)) (D' : List Handle) (dw' : List (BitVec 32)) (ws' : List (BitVec 64))
    (D2' : List Handle) (dw2' : List (BitVec 32)) (ws2' : List (BitVec 64)) (b : Bool)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : aws'.length = aWords ∧ StampsLe gen' aws' ∧
      ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.n.gen x.n.aws gen' aws')
    (hD : x.D <+: D') (hD2 : x.D2 <+: D2') (hR : RInv x.n.st D' dw' ws') (hR2 : RInv2 x.n.st D' D2' dw2' ws2')
    (hans : allLPDefinedH x.n.st (names x.n.pv) t.regs.rsi.toBitVec.toNat = some b)
    (hres : st.regs.rax.toBitVec.toNat = b.toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (NCells x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec gen' aws' t.regs.rsp.toBitVec ∗
        (RCells (t.regs.r14.toBitVec + rOff) D' dw' ws' ∗
          (R2Cells (t.regs.r14.toBitVec + rOff) D2' dw2' ws2' ∗ R)))) :
    askC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hans, hres⟩⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (entails_trans ?_ (sepConj_mono (pointsTo64_memRegion _ ra.toBitVec)
    (sepConj_mono_left
      (ask_post_intro (t := t.noMem) gen' aws' D' dw' ws' D2' dw2' ws2' hφ hD hD2 hR hR2)))) hm
  xent

/-! ## The cut table -/

/-- The answer function `lp_go` is run with: the memo-free answer at the list's names. -/
def ansN (x : NArgs) : Handle → Option Bool := lpAns x.st (names x.pv)

/-- The callee-saved registers that stay in their registers past the pushes (`rbx` and `r12` are on the stack). -/
def Saved4 (t s : MachineData) : Prop :=
  s.regs.rbp = t.regs.rbp ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15

/-- What holds at `all_lparams_defined__other`: three words pushed, `rbx` the region, `r12` the list, the first
dictionary's contents `D`, `dw`, `ws` after `lpu_go_set`, the handle's `hasLP` bit set. -/
def OPre (x : AArgs) (t s : MachineData) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) :
    Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ Saved4 t s ∧
    s.regs.rbx.toBitVec = t.regs.r14.toBitVec + rOff ∧ s.regs.r12 = t.regs.rdi ∧ s.df = false ∧ Kept t s ∧
    askC.args x t ∧ askC.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8 ∧
    x.D <+: D ∧ RInv x.n.st D dw ws ∧ x.n.st.hasLP t.regs.rsi.toBitVec.toNat = true

/-- The memory at `all_lparams_defined__other`: the return cell, the two saved words, the pad holding the handle,
`allLPN`'s cells below the three words, the first dictionary at `D`, `dw`, `ws`, the second as at the call. -/
def OMem (x : AArgs) (R : SepProp) (ra : Int64) (t : MachineData) (D : List Handle) (dw : List (BitVec 32))
    (ws : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rsi.toBitVec) ∗
    (NCells x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec x.n.gen x.n.aws
        (t.regs.rsp.toBitVec - 24#64) ∗
      (RCells (t.regs.r14.toBitVec + rOff) D dw ws ∗ (R2Cells (t.regs.r14.toBitVec + rOff) x.D2 x.dw2 x.ws2 ∗ R)))

def Mid2 (x : AArgs) (t s : MachineData) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64))
    (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ Saved4 t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi.toBitVec.toNat = t.regs.rsi.toBitVec.toNat ∧ askC.args x t ∧
    askC.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8 ∧
    x.D <+: D ∧ RInv x.n.st D dw ws ∧ x.D2 <+: D2 ∧ RInv2 x.n.st D D2 dw2 ws2

def MidMem2 (x : AArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (aws : List (BitVec 64))
    (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) (D2 : List Handle) (dw2 : List (BitVec 32))
    (ws2 : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
    (NCells x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec g aws (t.regs.rsp.toBitVec - 24#64) ∗
      (RCells (t.regs.r14.toBitVec + rOff) D dw ws ∗ (R2Cells (t.regs.r14.toBitVec + rOff) D2 dw2 ws2 ∗ R)))

inductive ACut
  | ask
  | other (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64))
  | base (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) (D2 : List Handle)
      (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64))
  | go (g : BitVec 32) (aws : List (BitVec 64)) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64))
      (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64))

/-- What holds at `all_lparams_defined__ask`: three words pushed, `r12` the list, the handle's `hasLP` bit set. -/
def APre (x : AArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ Saved4 t s ∧ s.regs.r12 = t.regs.rdi ∧ s.df = false ∧ Kept t s ∧ askC.args x t ∧ askC.acc x t ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8 ∧ x.n.st.hasLP t.regs.rsi.toBitVec.toNat = true

def askCuts (x : AArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ACut where
  lab
    | .ask => "all_lparams_defined__ask"
    | .other .. => "all_lparams_defined__other"
    | .base .. => "all_lparams_defined__base"
    | .go .. => "all_lparams_defined__go"
  pre
    | .ask => fun s => APre x t s
    | .other D dw ws => fun s => OPre x t s D dw ws
    | .base D dw ws D2 dw2 ws2 => fun s => Mid2 x t s D dw ws D2 dw2 ws2
    | .go g aws D dw ws D2 dw2 ws2 => fun s => Mid2 x t s D dw ws D2 dw2 ws2 ∧
        aws.length = aWords ∧ MemoOK (LpP (ansN x.n)) lpKind g aws ∧ StampsLe g aws ∧
        ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.n.gen x.n.aws g aws
  mem
    | .ask => fun _ => SepProp.Satisfies (OMem x R ra t x.D x.dw x.ws)
    | .other D dw ws => fun _ => SepProp.Satisfies (OMem x R ra t D dw ws)
    | .base D dw ws D2 dw2 ws2 => fun _ => SepProp.Satisfies (MidMem2 x R ra t x.n.gen x.n.aws D dw ws D2 dw2 ws2)
    | .go g aws D dw ws D2 dw2 ws2 => fun _ => SepProp.Satisfies (MidMem2 x R ra t g aws D dw ws D2 dw2 ws2)
  meas
    | .ask => fun _ => 3
    | .other .. => fun _ => 2
    | .base .. => fun _ => 1
    | .go .. => fun _ => 0

/-- What `lp_go`'s answer 0 says, at the state behind the call: over any two states, so that nothing is unfolded where it is used. -/
theorem lpNo_call {ans : Handle → Option Bool} {h : Handle} {s s' : MachineData} (H : ConLecheX86.F2.Prove.F9.Lp.LpNo ans h (afterCall s s').regs) :
    ans h = some false ∨ s'.regs.r10.toBitVec = 0#64 := H

/-! ## The regions -/

set_option maxHeartbeats 1000000 in
theorem t_go {k : Nat} (hk : XInfixAt TopCode.codeTop k)
    (hlp : ∀ ans, (lpGoC ans).Meets 0 (Kraken.Labels.label! "lp_go"))
    (x : AArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (aws : List (BitVec 64))
    (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) (D2 : List Handle) (dw2 : List (BitVec 32))
    (ws2 : List (BitVec 64)) :
    (askCuts x R ra t).Region (askC.Outcome 0 x R ra t) (.go g aws D dw ws D2 dw2 ws2) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved4, hdf, hkept, hdiT, hsiT, hargs, hacc, hal16, hretT, hDp, hRinv, hD2p, hRinv2⟩, hl, hmo,
    hsg, hlive⟩ := hpre
  obtain ⟨hargsN, hRinv0, hRb, hRinv20, hRb2, hlo48⟩ := id hargs
  obtain ⟨hwf, har, hve, hps, hml, hst, hslack, hA, hlo⟩ := id hargsN
  obtain ⟨haccN, hwR, hwT, hwD2, hwS⟩ := id hacc
  obtain ⟨hrB, hrP, hrL, hwG, hr928, hwA, hsa⟩ := id haccN
  obtain ⟨hbp, h13, h14, h15⟩ := id hsaved4
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [MidMem2]
  rw [← hsp, e1, e2, e0]
  simp only [NCells]
  rw [← h14, ← h15, ← hdiT]
  rw [← h14] at hrL hwG hr928
  rw [← h15] at hrB
  rw [← hdiT] at hrP
  obtain ⟨ve, hvE⟩ := Option.isSome_iff_exists.mp hve
  have hkind := ConLecheX86.Prove.F9.Lp.kind_of_viewE ⟨ve, hvE⟩
  have hRd : RdOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).1
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
    exact this
  have hR8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by rw [← e0]; exact hretT
  xrun hk
  generalize Flags.add (6291456#64) x.n.A = fl
  generalize (18446744073709551615#64 : BitVec 64) = rr
  generalize hAb : x.n.A + 6291456#64 = Ab
  refine wpS_callLp (ans := ansN x.n) (Rq := fun _ _ => True)
    (F := ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
      ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.n.A) ∗ (RCells (s.regs.r14.toBitVec + rOff) D dw ws ∗
        (R2Cells (s.regs.r14.toBitVec + rOff) D2 dw2 ws2 ∗ R))) ?_ (hlp _)
    ⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, x.n.st, x.n.us, s.regs.rdi.toBitVec, x.n.pv, x.n.A, aws, g, x.n.lo,
      x.n.lim, t.regs.rsi.toBitVec.toNat⟩ aws ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_
  · xtgt
  ·
    xnormt
    refine SepProp.entails_trans ?_ go_mem
    simp only [NCells]
    xent
  · xnormt <;> rfl
  · xnormt <;> rfl
  · xnormt <;> exact hAb.symm
  · xnormt <;> rfl
  · xnormt <;> exact hsiT
  · exact hwf
  · exact har
  · exact hkind
  · exact hps
  · exact ConLecheX86.Prove.F9.Lp.lpAns_spec hwf.toWF
  · exact hl
  · exact hmo
  · exact hsg
  · exact hslack
  · exact hA
  · exact fun _ => trivial
  · exact hrB
  · exact hrP
  · exact hrL
  · exact hwG
  · exact hwA
  · xnormt
    lia
  · xnormt
    have := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  · xnormt
    lia
  · xnormt <;> exact hdf
  ·
    intro s2 aws' hansw hl' hm' hs' hlive'
    rcases hansw.split with ⟨h0, hno⟩ | ⟨h1, hyes⟩
    ·
      xnorm_at h0
      have hno' := lpNo_call hno
      dsimp only at hno'
      have ht0 : (s2.regs.rax.toBitVec.setWidth 32 == 0#32) = true := by rw [show s2.regs.rax.toBitVec = 0#64 from h0]; rfl
      xrun hk
      ·
        xend
        refine Or.inr ⟨⟨⟨GiveUp.exhausted, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩, rfl⟩, by xdrop hm⟩
        · xnormt <;> exact h14
        · xnormt <;> exact h15
        · xnormt <;> rfl
        · xnormt <;> exact hkept.1
        · xnormt <;> exact hkept.2.1
        · xnormt <;> exact hkept.2.2.1
        · xnormt <;> exact hkept.2.2.2
      · rename_i hr10
        have hb : ansN x.n t.regs.rsi.toBitVec.toNat = some false := by
          rcases hno' with h | h
          · exact h
          · exact absurd h (by simpa using hr10)
        xend
        have hm2 := SepProp.Satisfies.mono (ret_mem (x := x.n) (S := s.regs.r14.toBitVec) (B := s.regs.r15.toBitVec)
          (L := s.regs.rdi.toBitVec) (r := s.regs.rsp.toBitVec) (by rw [← e0]; lia)) hm
        rw [← e0, h14, h15, hdiT] at hm2
        refine ask_ret g aws' D dw ws D2 dw2 ws2 false ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
          ⟨hl', hs', fun k hk hne => (hlive k hk hne).trans (hlive' k hk hne)⟩ hDp hD2p hRinv hRinv2
          (by rw [ConLecheX86.Prove.F9.Lp.allLPDefinedH_eq hwf.toWF ⟨ve, hvE⟩]; exact hb) ?_ hm2
        · xnormt
          rw [e0]
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · xnormt <;> rfl
        · xnormt <;> rfl
        · xnormt <;> exact hbp
        · xnormt <;> rfl
        · xnormt <;> exact h13
        · xnormt <;> exact h14
        · xnormt <;> exact h15
        · xnormt <;> exact hkept.1
        · xnormt <;> exact hkept.2.1
        · xnormt <;> exact hkept.2.2.1
        · xnormt <;> exact hkept.2.2.2
        · xnormt
          rw [(show s2.regs.rax.toBitVec = 0#64 from h0)]
          rfl
    ·
      xnorm_at h1
      have ht1 : (s2.regs.rax.toBitVec.setWidth 32 == 0#32) = false := by rw [show s2.regs.rax.toBitVec = 1#64 from h1]; rfl
      xrun hk
      xend
      have hm2 := SepProp.Satisfies.mono (ret_mem (x := x.n) (S := s.regs.r14.toBitVec) (B := s.regs.r15.toBitVec)
        (L := s.regs.rdi.toBitVec) (r := s.regs.rsp.toBitVec) (by rw [← e0]; lia)) hm
      rw [← e0, h14, h15, hdiT] at hm2
      refine ask_ret g aws' D dw ws D2 dw2 ws2 true ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
        ⟨hl', hs', fun k hk hne => (hlive k hk hne).trans (hlive' k hk hne)⟩ hDp hD2p hRinv hRinv2
        (by rw [ConLecheX86.Prove.F9.Lp.allLPDefinedH_eq hwf.toWF ⟨ve, hvE⟩]; exact hyes) ?_ hm2
      · xnormt
        rw [e0]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · xnormt <;> rfl
      · xnormt <;> rfl
      · xnormt <;> exact hbp
      · xnormt <;> rfl
      · xnormt <;> exact h13
      · xnormt <;> exact h14
      · xnormt <;> exact h15
      · xnormt <;> exact hkept.1
      · xnormt <;> exact hkept.2.1
      · xnormt <;> exact hkept.2.2.1
      · xnormt <;> exact hkept.2.2.2
      · xnormt
        rw [(show s2.regs.rax.toBitVec = 1#64 from h1)]
        rfl
  ·
    intro ra' a' s' hg hcl hm'
    refine Runs.done (Or.inl (Or.inr ⟨⟨GiveUpAt.trans hg ?_ ?_ ⟨?_, ?_, ?_, ?_⟩, hcl⟩,
      anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs hm'))))))⟩))
    · xnormt <;> exact h14
    · xnormt <;> exact h15
    · xnormt <;> exact hkept.1
    · xnormt <;> exact hkept.2.1
    · xnormt <;> exact hkept.2.2.1
    · xnormt <;> exact hkept.2.2.2

set_option maxHeartbeats 1000000 in
theorem t_base {k : Nat} (hk : XInfixAt TopCode.codeTop k) (hw : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : AArgs) (R : SepProp) (ra : Int64) (t : MachineData) (D : List Handle) (dw : List (BitVec 32))
    (ws : List (BitVec 64)) (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) :
    (askCuts x R ra t).Region (askC.Outcome 0 x R ra t) (.base D dw ws D2 dw2 ws2) := by
  xenter hk
  obtain ⟨hsp, hsaved4, hdf, hkept, hdiT, hsiT, hargs, hacc, hal16, hretT, hDp, hRinv, hD2p, hRinv2⟩ := hpre
  obtain ⟨hargsN, hRinv0, hRb, hRinv20, hRb2, hlo48⟩ := id hargs
  obtain ⟨hwf, har, hve, hps, hml, hst, hslack, hA, hlo⟩ := id hargsN
  obtain ⟨haccN, hwR, hwT, hwD2, hwS⟩ := id hacc
  obtain ⟨hrB, hrP, hrL, hwG, hr928, hwA, hsa⟩ := id haccN
  obtain ⟨hbp, h13, h14, h15⟩ := id hsaved4
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hc32 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h32n : (t.regs.rsp.toBitVec - 32#64).toNat = t.regs.rsp.toBitVec.toNat - 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  simp only [MidMem2, NCells]
  rw [← h14, ← h15]
  rw [← h14] at hrL hwG hr928
  rw [← h15] at hrB
  xrun hk
  ·
    rename_i hc
    have hnc : x.n.gen.toNat + 1 < 2 ^ 32 := by simp only [decide_eq_false_iff_not] at hc; lia
    have hb := memo_bump hst hnc
    xcut (.go (x.n.gen + 1#32) x.n.aws D dw ws D2 dw2 ws2)
    · exact ⟨⟨hsp, hsaved4, hdf, hkept, hdiT, hsiT, hargs, hacc, hal16, hretT, hDp, hRinv, hD2p, hRinv2⟩, hml,
        hb.1 _ _ (by decide), hb.2.1, fun j hj _ => LiveFrom.bump hj hst hnc⟩
    · simp only [MidMem2, NCells]
      rw [← h14, ← h15]
      xsep hm
  ·
    have hwr := memo_wrap hml
    rw [split_call (lo := x.n.lo) (r := t.regs.rsp.toBitVec) (by lia)]
    xcallHe hw with (⟨x.n.aws, x.n.A, x.n.gen + 1#32⟩ : WrapArgs) (frame := Fw)
    case Fw =>
      exact (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
        (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.n.us) ∗
        ConLecheX86.Prove.F9.pointsToWords32RO t.regs.rdi.toBitVec x.n.pv ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.n.lim) ∗
        memRegion x.n.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.n.lo.toNat) ∗
        (RCells (s.regs.r14.toBitVec + rOff) D dw ws ∗ (R2Cells (s.regs.r14.toBitVec + rOff) D2 dw2 ws2 ∗ R))
    case hd => lia
    case hmem =>
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hc32, memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs => exact ⟨hml, hA⟩
    case hacc =>
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hwA, hwG, hr928⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hc32]
      exact (hsa.below (n := 32) (by lia)).guard (by rw [h32n]; lia)
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨-, hdi', hsi', -, -, -, -⟩ := hres
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hc32, memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hdi' hsi'
      xcut (.go 1#32 (clearStamps x.n.aws) D dw ws D2 dw2 ws2)
      · exact ⟨⟨hsp, hsaved4, rfl, hkept, hdi'.trans hdiT, by rw [hsi']; exact hsiT, hargs, hacc, hal16, hretT,
          hDp, hRinv, hD2p, hRinv2⟩, (length_clearStamps _).trans hml, hwr.1 _ _ (by decide), hwr.2.1,
          fun j hj _ => LiveFrom.wrap hj hml⟩
      · simp only [MidMem2, NCells]
        rw [← h14, ← h15, split_call (lo := x.n.lo) (r := t.regs.rsp.toBitVec) (by lia)]
        xsep hm

set_option maxHeartbeats 1000000 in
theorem t_other {k : Nat} (hk : XInfixAt TopCode.codeTop k)
    (hgo2 : lpu2C.Meets 0 (Kraken.Labels.label! "lpu2_go"))
    (hsub2 : Sub.lpu2SubsetC.Meets 0 (Kraken.Labels.label! "lpu2_subset"))
    (x : AArgs) (R : SepProp) (ra : Int64) (t : MachineData) (D : List Handle) (dw : List (BitVec 32))
    (ws : List (BitVec 64)) :
    (askCuts x R ra t).Region (askC.Outcome 0 x R ra t) (.other D dw ws) := by
  xenter hk
  obtain ⟨hsp, hsaved4, hrbx, hr12, hdf, hkept, hargs, hacc, hal16, hretT, hDp, hRinv, hlpT⟩ := hpre
  obtain ⟨hargsN, hRinv0, hRb, hRinv20, hRb2, hlo48⟩ := id hargs
  obtain ⟨hwf, har, hve, hps, hml, hst, hslack, hA, hlo⟩ := id hargsN
  obtain ⟨haccN, hwR, hwT, hwD2, hwS⟩ := id hacc
  obtain ⟨hrB, hrP, hrL, hwG, hr928, hwA, hsa⟩ := id haccN
  obtain ⟨hbp, h13, h14, h15⟩ := id hsaved4
  obtain ⟨ve, hvE⟩ := Option.isSome_iff_exists.mp hve
  obtain ⟨wv, hwv, hkind⟩ := ConLecheX86.Prove.F9.Lp.kind_of_viewE ⟨ve, hvE⟩
  obtain ⟨Uf, hUf⟩ : ∃ Uf : Handle → Option (List Handle), Uf = usedN x.n.st := ⟨_, rfl⟩
  have hUs : ConLecheX86.Hand.Lp.UsedSpec x.n.st Uf := by rw [hUf]; exact usedN_spec hwf.toWF
  have hI : LpInvU x.n.st Uf D ws := by rw [hUf]; exact hRinv.2.2
  have hI2 : LpInv2 x.n.st Uf D x.D2 x.ws2 := by rw [hUf]; exact hRinv20.2.2.prefix1 hDp hRinv.2.2.nodup
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.n.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hRd : RdOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).1
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
    exact this
  have hR8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by rw [← e0]; exact hretT
  have hrP' : RdOK s.regs.r12.toBitVec (4 * x.n.pv.length) := by rw [hr12]; exact hrP
  simp only [OMem]
  rw [← hsp, e1, e2, e0, ← hrbx]
  simp only [NCells]
  rw [← h14, ← h15]
  rw [← hrbx] at hwR hwT hwD2 hwS hRb2
  rw [← h14] at hrL hwG hr928
  rw [← h15] at hrB
  xrun hk
  refine wpS_callU2 (Rq := fun _ _ => True)
    (F := (s.regs.rsp.toBitVec ↦₆₄ t.regs.rsi.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
      ConLecheX86.Prove.F9.pointsToWords32RO t.regs.rdi.toBitVec x.n.pv ∗
      ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.n.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.n.A) ∗
      (x.n.A ↦₆₄* x.n.aws) ∗ R)
    ?_ hgo2
    ⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, x.n.st, x.n.us, s.regs.rbx.toBitVec, Uf, D, dw, ws, x.D2, x.dw2,
      x.ws2, x.n.lo, x.n.lim, t.regs.rsi.toBitVec.toNat⟩
    ?_ ?_ trivial hrB hrL (RdOK.of_wr hwR) (RdOK.of_wr hwT) hwD2 hwS ?_ ?_ ?_ ?_ ?_ ?_
  · xtgt
  ·
    simp only [U2Cells]
    xent
  ·
    exact ⟨rfl, rfl, rfl, rfl, hwf, har, ⟨wv, hwv, hkind⟩, hlpT, hUs, hI, hRinv.1, hRinv.2.1, hI2, hRinv20.1,
      hRinv20.2.1, hlo48, hRb2⟩
  ·
    show x.n.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat
    lia
  ·
    exact hsa8
  ·
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    lia
  · exact hdf
  ·
    intro s3 D2' dw2' ws2' hpost
    obtain ⟨hD2p, hdict2', hlen2', hinv2'0, hclaim⟩ := hpost
    dsimp only at hD2p hinv2'0 hclaim
    have hinv2' : LpInv2 x.n.st (usedN x.n.st) D D2' ws2' := by rw [← hUf]; exact hinv2'0
    rw [afterCall_noMem_rax, afterCall_noMem_rdx] at hclaim
    xrun hk
    ·
      rename_i _ hmsb
      have hmsb' : s3.regs.rdx.toBitVec.getMsbD 0 = false := by
        rw [← BitVec.msb_eq_getMsbD_zero]; exact hmsb
      obtain ⟨N0, N1, N2, -, ha, hb2, -, -, -⟩ := hclaim hmsb'
      simp only [U2Cells, RCells, R2Cells, d2Off]
      rw [split_call0 (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by lia)]
      xcallHe hsub2 with (⟨s.regs.rbx.toBitVec, dw, D, dw2', D2', x.n.pv, s3.regs.rax.toBitVec,
          s3.regs.rdx.toBitVec⟩ : Sub.Args) (frame := Fs)
      case Fs =>
        exact (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.n.us) ∗
          ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.n.lim) ∗
          ((s.regs.rbx.toBitVec + 256#64) ↦₃₂ BitVec.ofNat 32 D.length) ∗ ((s.regs.rbx.toBitVec + tOff) ↦₆₄* ws) ∗
          ((s.regs.rbx.toBitVec + c2Off) ↦₃₂ BitVec.ofNat 32 D2'.length) ∗
          ((s.regs.rbx.toBitVec + sOff) ↦₆₄* ws2') ∗
          memRegion x.n.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.n.lo.toNat) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.rsi.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.n.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.n.A) ∗
          (x.n.A ↦₆₄* x.n.aws) ∗ R
      case hd => lia
      case hmem =>
        simp only [Sub.lpu2SubsetC, Sub.DCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hr12, memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => xnormt; lia
      case hdf => rfl
      case hargs =>
        exact ⟨rfl, rfl, rfl, ⟨hI.length_le, hI.nodup, hRinv.1⟩, ⟨hinv2'.length_le, hinv2'.nodup, hdict2'⟩, hps,
          Sub.bits_lt_of_mask ha, Sub.bits_lt_of_mask hb2⟩
      case hacc =>
        simp only [Sub.lpu2SubsetC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨(RdOK.of_wr hwR).within (by simp), (RdOK.of_wr hwD2).within (by simp), hrP'⟩
      case hstk =>
        simp only [Reg64s.get64]
        exact hsa8.guard (slack := 0) (by rw [← e3]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s4 hres
        obtain ⟨⟨b, hb, hrax⟩, -⟩ := hres
        rw [afterCall_noMem_rax] at hrax
        dsimp only at hb
        obtain ⟨N, hN, hiff⟩ := Sub.maskIn2_iff_subset hclaim hmsb' (names x.n.pv)
        rw [hUf] at hN
        have h1 : b = true ↔ ∀ n ∈ N, n ∈ names x.n.pv := hb.trans hiff
        have hans : allLPDefinedH x.n.st (names x.n.pv) t.regs.rsi.toBitVec.toNat = some b := by
          rw [allLP_of_usedN hvE hN]
          congr 1
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_iff, h1]
          simp only [List.contains_iff_mem]
        simp only [Sub.lpu2SubsetC, Sub.DCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hr12, memRegion_zero, SepProp.emp_sepConj]
        xrun hk
        xend
        refine ask_ret x.n.gen x.n.aws D dw ws D2' dw2' ws2' b ?_ rfl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ Kept.intro
          ⟨hml, hst, fun j _ _ => LiveFrom.refl j _ _⟩ hDp hD2p hRinv ⟨hdict2', hlen2', hinv2'⟩ hans hrax ?_
        · xnormt
          rw [e0]
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · xnormt <;> rfl
        · xnormt <;> exact hbp
        · xnormt <;> rfl
        · xnormt <;> exact h13
        · xnormt <;> exact h14
        · xnormt <;> exact h15
        · refine Satisfies.mono (ret_cells (x := x.n) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.r12.toBitVec)
            (v3 := t.regs.rsi.toBitVec) (by lia)) ?_
          rw [← hsp, e1, e2, e3, e0, ← hrbx, ← h14, ← h15]
          simp only [RCells, R2Cells, d2Off]
          xsep hm
    ·
      xcut (.base D dw ws D2' dw2' ws2')
      · exact ⟨hsp, ⟨hbp, h13, h14, h15⟩, rfl, Kept.intro, hr12, rfl, hargs, hacc, hal16, hretT, hDp, hRinv,
          hD2p, ⟨hdict2', hlen2', hinv2'⟩⟩
      · have hm2 := SepProp.Satisfies.mono padW hm
        simp only [MidMem2, NCells, U2Cells] at hm2 ⊢
        rw [← hsp, e1, e2, e0, ← hrbx, ← h14, ← h15]
        xsep hm2
  ·
    intro ra' a' s' hg hcl hm'
    refine Runs.done (Or.inl (Or.inr ⟨⟨GiveUpAt.trans hg ?_ ?_ Kept.intro, hcl⟩,
      anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs hm')))))))⟩))
    · xnormt <;> exact h14
    · xnormt <;> exact h15

set_option maxHeartbeats 1000000 in
theorem t_ask {k : Nat} (hk : XInfixAt TopCode.codeTop k)
    (hset : lpuSetC.Meets 0 (Kraken.Labels.label! "lpu_go_set"))
    (hsub : Lpu.Sub.lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset"))
    (x : AArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (askCuts x R ra t).Region (askC.Outcome 0 x R ra t) .ask := by
  xenter hk
  obtain ⟨hsp, hsaved4, hr12, hdf, hkept, hargs, hacc, hal16, hretT, hlpT⟩ := hpre
  obtain ⟨hargsN, hRinv0, hRb, hRinv20, hRb2, hlo48⟩ := id hargs
  obtain ⟨hwf, har, hve, hps, hml, hst, hslack, hA, hlo⟩ := id hargsN
  obtain ⟨haccN, hwR, hwT, hwD2, hwS⟩ := id hacc
  obtain ⟨hrB, hrP, hrL, hwG, hr928, hwA, hsa⟩ := id haccN
  obtain ⟨hbp, h13, h14, h15⟩ := id hsaved4
  obtain ⟨ve, hvE⟩ := Option.isSome_iff_exists.mp hve
  obtain ⟨wv, hwv, hkind⟩ := ConLecheX86.Prove.F9.Lp.kind_of_viewE ⟨ve, hvE⟩
  obtain ⟨Uf, hUf⟩ : ∃ Uf : Handle → Option (List Handle), Uf = usedN x.n.st := ⟨_, rfl⟩
  have hUs : ConLecheX86.Hand.Lp.UsedSpec x.n.st Uf := by rw [hUf]; exact usedN_spec hwf.toWF
  have hI0 : LpInvU x.n.st Uf x.D x.ws := by rw [hUf]; exact hRinv0.2.2
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.n.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hRd : RdOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).1
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
    exact this
  have hR8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hRd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := by rw [← e0]; exact hretT
  have hrP' : RdOK s.regs.r12.toBitVec (4 * x.n.pv.length) := by rw [hr12]; exact hrP
  simp only [OMem]
  rw [← hsp, e1, e2, e0]
  simp only [NCells]
  rw [← h14, ← h15]
  rw [← h14] at hrL hwG hr928 hwR hwT hRb
  rw [← h15] at hrB
  xrun hk
  have hRbe : s.regs.r14.toBitVec + rOff = s.regs.r14.toBitVec + 276824064#64 := rfl
  rw [hRbe] at hwR hwT hRb ⊢
  generalize hRbE : s.regs.r14.toBitVec + 276824064#64 = Rb at hwR hwT hRb ⊢
  refine wpS_callU (Rq := fun y _ => y.st.hasLP y.h = true ∧ True)
    (F := (s.regs.rsp.toBitVec ↦₆₄ t.regs.rsi.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
      ConLecheX86.Prove.F9.pointsToWords32RO t.regs.rdi.toBitVec x.n.pv ∗
      ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.n.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.n.A) ∗
      (x.n.A ↦₆₄* x.n.aws) ∗ R2Cells Rb x.D2 x.dw2 x.ws2 ∗ R)
    ?_ hset
    ⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, x.n.st, x.n.us, Rb, Uf, x.D,
      x.dw, x.ws, x.n.lo, x.n.lim, t.regs.rsi.toBitVec.toNat⟩
    ?_ ?_ ⟨hlpT, trivial⟩ hrB hrL hwR hwT ?_ ?_ ?_ hdf ?_ ?_
  · xtgt
  ·
    xnormt
    simp only [UCells]
    xent
  ·
    refine ⟨?_, ?_, ?_, ?_, hwf, har, ⟨wv, hwv, hkind⟩, hUs, hI0, hRinv0.1,
      hRinv0.2.1, hslack, hRb⟩
    · xnormt <;> rfl
    · xnormt <;> rfl
    · xnormt <;> rfl
    · xnormt <;> rfl
  ·
    xnormt
    lia
  ·
    xnormt
    exact hsa8
  ·
    xnormt
    lia
  ·
    intro s' D' dw' ws' hpost
    obtain ⟨hDp, hdict', hlen', hinv0', hclaim⟩ := hpost
    dsimp only at hinv0'
    have hinv' : LpInvU x.n.st (usedN x.n.st) D' ws' := by rw [← hUf]; exact hinv0'
    xrun hk
    ·
      xcut (.other D' dw' ws')
      · exact ⟨hsp, ⟨hbp, h13, h14, h15⟩, hRbE.symm.trans (by rw [h14]), hr12, rfl, Kept.intro, hargs, hacc,
          hal16, hretT, hDp, ⟨hdict', hlen', hinv'⟩, hlpT⟩
      · simp only [OMem, NCells, UCells] at hm ⊢
        rw [← hRbE] at hm
        rw [← hsp, e1, e2, e0, ← h14, ← h15, hRbe]
        xsep hm
    ·
      rename_i _ hmsb
      have hmsb' : s'.regs.rax.toBitVec.getMsbD 0 = false := by rw [← BitVec.msb_eq_getMsbD_zero]; exact hmsb
      rw [afterCall_noMem_rax] at hclaim
      dsimp only at hclaim
      rw [hUf] at hclaim
      obtain ⟨N, hN, hmN, hND⟩ := hclaim hmsb'
      simp only [UCells, RCells]
      rw [split_call0 (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by lia)]
      xcallHe hsub with (⟨Rb, dw', D', x.n.pv, s'.regs.rax.toBitVec⟩ : Lpu.Sub.Args)
        (frame := Fs)
      case Fs =>
        exact (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.n.us) ∗
          ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.n.lim) ∗ ((Rb + tOff) ↦₆₄* ws') ∗
          memRegion x.n.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.n.lo.toNat) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.rsi.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.n.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.n.A) ∗
          (x.n.A ↦₆₄* x.n.aws) ∗ R2Cells Rb x.D2 x.dw2 x.ws2 ∗ R
      case hd => lia
      case hmem =>
        simp only [Lpu.Sub.lpuSubsetC, Lpu.Sub.DCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [hr12, memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => xnormt; lia
      case hdf => rfl
      case hargs =>
        exact ⟨rfl, rfl, ⟨hinv'.length_le, hinv'.nodup, hdict'⟩, hps⟩
      case hacc =>
        simp only [Lpu.Sub.lpuSubsetC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨(RdOK.of_wr hwR).within (by simp), hrP'⟩
      case hstk =>
        simp only [Reg64s.get64]
        exact hsa8.guard (slack := 0) (by rw [← e3]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s2 hres
        obtain ⟨⟨b, hb, hrax⟩, -⟩ := hres
        rw [afterCall_noMem_rax] at hrax
        dsimp only at hb
        have h1 : b = true ↔ ∀ n ∈ N, n ∈ names x.n.pv := hb.trans (Lpu.Sub.maskIn_iff_subset hmN hND)
        have hans : allLPDefinedH x.n.st (names x.n.pv) t.regs.rsi.toBitVec.toNat = some b := by
          rw [allLP_of_usedN hvE hN]
          congr 1
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_iff, h1]
          simp only [List.contains_iff_mem]
        simp only [Lpu.Sub.lpuSubsetC, Lpu.Sub.DCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [hr12, memRegion_zero, SepProp.emp_sepConj]
        xrun hk
        xend
        refine ask_ret x.n.gen x.n.aws D' dw' ws' x.D2 x.dw2 x.ws2 b ?_ rfl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          Kept.intro ⟨hml, hst, fun j _ _ => LiveFrom.refl j _ _⟩ hDp (List.prefix_refl _)
          ⟨hdict', hlen', hinv'⟩
          ⟨hRinv20.1, hRinv20.2.1, hRinv20.2.2.prefix1 hDp hinv'.nodup⟩ hans hrax ?_
        · xnormt
          rw [e0]
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · xnormt <;> rfl
        · xnormt <;> exact hbp
        · xnormt <;> rfl
        · xnormt <;> exact h13
        · xnormt <;> exact h14
        · xnormt <;> exact h15
        · refine Satisfies.mono (ret_cells (x := x.n) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.r12.toBitVec)
            (v3 := t.regs.rsi.toBitVec) (by lia)) ?_
          rw [← hRbE] at hm
          rw [← hsp, e1, e2, e3, e0, ← h14, ← h15, hRbe]
          simp only [RCells]
          xsep hm
  ·
    intro ra' a' s' hg hcl hm'
    refine Runs.done (Or.inl (Or.inr ⟨⟨GiveUpAt.trans hg ?_ ?_ Kept.intro, hcl⟩,
      anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs (anyAbs hm'))))))))⟩))
    · xnormt <;> exact h14
    · xnormt <;> exact h15

/-- **From `all_lparams_defined__ask` every run has the outcome** of `askC`, at every placement `k` of the function's code, given the contracts of `walk_wrap`, of `lp_go` at every answer
function, of `lpu_go_set`, `lpu_subset`, `lpu2_go` and `lpu2_subset`. -/
theorem ask_runs {k : Nat} (hk : XInfixAt TopCode.codeTop k)
    (hw : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hlp : ∀ ans, (lpGoC ans).Meets 0 (Kraken.Labels.label! "lp_go"))
    (hset : lpuSetC.Meets 0 (Kraken.Labels.label! "lpu_go_set"))
    (hsub : Lpu.Sub.lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset"))
    (hgo2 : lpu2C.Meets 0 (Kraken.Labels.label! "lpu2_go"))
    (hsub2 : Sub.lpu2SubsetC.Meets 0 (Kraken.Labels.label! "lpu2_subset"))
    (x : AArgs) (R : SepProp) (ra : Int64) (t : MachineData) {s : MachineData} (hp : APre x t s) (hm : s.dmem ⊨ OMem x R ra t x.D x.dw x.ws) :
    Runs (Kraken.Labels.label! "all_lparams_defined__ask") s (askC.Outcome 0 x R ra t) :=
  (askCuts x R ra t).runs_label (fun
    | .ask => t_ask hk hset hsub x R ra t
    | .other D dw ws => t_other hk hgo2 hsub2 x R ra t D dw ws
    | .base D dw ws D2 dw2 ws2 => t_base hk hw x R ra t D dw ws D2 dw2 ws2
    | .go g aws D dw ws D2 dw2 ws2 => t_go hk hlp x R ra t g aws D dw ws D2 dw2 ws2)
    .ask rfl hp hm

end ConLecheX86.Hand.Prove.Lpu2.Ask
