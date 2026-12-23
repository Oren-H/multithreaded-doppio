import ConLecheX86.Prove.F11.DpinsCuts
import ConLecheX86.Prove.F11.DpinsLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F11.Pins.R1c

open ConLecheX86.Prove.F11

variable [XHost]

/-- The displacement of H slot `j`: `8192 + 4 j`. -/
def dispH (j : Nat) : Int64 := Int64.ofBitVec (BitVec.ofNat 64 (8192 + 4 * j))

/-- `cmpl <8192 + 4 j>(%r14), %eax`. -/
def cmpH (j : Nat) : Directive :=
  .instr (.regular .W64 .W32 (.cmp (.reg (.low .rax .W32))
    (.regOrMem (.mem ⟨some (.reg .r14), none, .int64 (dispH j)⟩))))

/-- `je cl_reject`. -/
def jzR : Directive := .instr (.regular .W64 .W64 (.jcc .z "cl_reject"))

/-- The compare pairs of the slots `js`, then `rest`. -/
def chainA : List Nat → Program → Program
  | [], r => r
  | j :: js, r => cmpH j :: jzR :: chainA js r

/-- **The compare chain.** From `s` with `eax = a`: every slot `j` of `js` read (`val j`); a hit exits at
`cl_reject` (any flags), the fall-through runs `rest` knowing `a ≠ val j` for every `j`. -/
theorem wpS_chain {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {M : DataMem → Prop}
    (rest : Program) (a : BitVec 32) (val : Nat → BitVec 32) :
    ∀ (js : List Nat) (s : MachineData), (s.regs.get64 .rax).setWidth 32 = a →
      (∀ j ∈ js, MemRd M (s.regs.get64 .r14 + (dispH j).toBitVec) .W32 (val j) ∧
        RdOK (s.regs.get64 .r14 + (dispH j).toBitVec) 4) →
      (∀ st, ExitS E (Kraken.Labels.label! "cl_reject") { s with status := st } M) →
      (∀ st, (∀ j ∈ js, a ≠ val j) → wpS rest Q E { s with status := st } M) →
      wpS (chainA js rest) Q E s M
  | [], s, _, _, _, hrest => hrest s.status (fun _ h => absurd h List.not_mem_nil)
  | j :: js, s, ha, hrd, hhit, hrest => by
    obtain ⟨hm, hr⟩ := hrd j List.mem_cons_self
    show wpS (cmpH j :: jzR :: chainA js rest) Q E s M
    refine wpS_cmp (a := a) (b := val j) ?_ (OpRdM.of_rm (RdM.mem AddrEq.base_disp hm hr)) ?_
    · rw [← ha]; exact RdM.reg32
    · refine wpS_jcc (fun _ => hhit _) fun hz => ?_
      rw [Cond.e_sub] at hz
      refine wpS_chain rest a val js _ ha (fun j' hj' => hrd j' (List.mem_cons_of_mem _ hj'))
        (fun st => hhit st) (fun st hne => hrest st ?_)
      intro j' hj'
      rcases List.mem_cons.1 hj' with rfl | hj'
      · intro he; rw [he] at hz; simp at hz
      · exact hne j' hj'

/-- The displacement as a number. -/
theorem dispH_toNat {j : Nat} (hj : j < 4096) : (dispH j).toBitVec.toNat = 8192 + 4 * j := by
  show (BitVec.ofNat 64 (8192 + 4 * j)).toNat = _
  rw [BitVec.toNat_ofNat]; omega

/-- **One H slot's read and access fact**, at every slot index `j < 4096`. -/
theorem slot_facts {P F : SepProp} {x : BitVec 64} {hs : List (BitVec 32)} (hl : hs.length = 4096)
    (hP : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (x + 8192#64) hs ∗ F)
    (hH : RdOK (x + 8192#64) 16384) (j : Nat) (hj : j < 4096) :
    MemRd (Satisfies P) (x + (dispH j).toBitVec) .W32 (hs.getD j 0#32) ∧
      RdOK (x + (dispH j).toBitVec) 4 := by
  have hd := dispH_toNat hj
  have hk : (x + (dispH j).toBitVec - (x + 8192#64)).toNat = 4 * j := by
    rw [X86WP.add_sub_add_cancel, BitVec.toNat_sub, hd]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨?_, RdOK.within hH (by rw [hk]; omega)⟩
  have := ConLecheX86.Prove.Store.MemRd.of_words32_in hP hk (by omega) (by rw [hl]; omega)
  rwa [show 4 * j / 4 = j by omega] at this

theorem pick2 {A B C : SepProp} : (A ∗ B) ∗ C ⊢ B ∗ (A ∗ C) := by
  rw [sepConj_comm A B, sepConj_assoc]; exact entails_refl _

/-- The memory's tail made opaque (cheaper steps): `P0` stands for `P` (fork R1b's `wpS_gen`). -/
theorem wpS_gen {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {X P : SepProp} (h : ∀ P0, P0 = P → wpS p Q E s (Satisfies (X ∗ P0))) : wpS p Q E s (Satisfies (X ∗ P)) :=
  h P rfl

/-- The RS entry's words and the H list pulled to the front of the loop's memory (fork R1b's `pullRS`). -/
theorem pullRS {A B C D E F G I J K L1 L2 M1 M2 M3 N O Z : SepProp} :
    A ∗ ((B ∗ C ∗ D ∗ E ∗ F) ∗ (G ∗ (I ∗ ((J ∗ (K ∗ ((L1 ∗ L2) ∗ (((M1 ∗ M2) ∗ M3) ∗ (N ∗ O))))) ∗ Z)))) =
      (M2 ∗ E) ∗ (A ∗ ((B ∗ C ∗ D ∗ F) ∗ (G ∗ (I ∗ ((J ∗ (K ∗ ((L1 ∗ L2) ∗ ((M1 ∗ M3) ∗ (N ∗ O))))) ∗ Z))))) := by
  ac_rfl

end ConLecheX86.Prove.F11.Pins.R1c
