import ConLecheX86.F2.Prove.F9.Sg.LiftCheck
import ConLecheX86.F2.Prove.F9.PinsC.ByteEnvMeets
import ConLecheX86.F2.Prove.Env.TestModelSlots
import ConLecheX86.F2.Prove.Env.LitGroupTest
import ConLecheX86.F2.Prove.Env.ByteArrTest

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.F2.Prove.Env.Tests
open ConLecheX86.Prove.F9.Pin (PinsOK)

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

/-- The constants that a view finds decode, where the view stands for an environment. -/
theorem foundDec_of {st : Store} {V : EnvV} {env : Env} (h : EnvOKV st V env) : FoundDec st V := by
  intro n c hc
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.findV_decCI_isSome h hc)
  cases hv : st.decCV c.cv with
  | some v => exact ⟨v, rfl⟩
  | none => cases c <;> simp_all [Store.decCI, CInfoH.cv]

variable [XHost] {A : ArmsIR}

/-- **A test without arguments at the arms' form**, from its contract over the cells it reads. -/
theorem envTestA_of_eC {T : Tables2} {sE : ESig Unit} {mE : EX → Unit → Bool} {f : Env → Bool} {l : Int64}
    (hP : PinsCIR A T) (h : (eC sE mE).Meets 0 l) (hn : sE.need ≤ 256)
    (hr : ∀ (x : QX T) (t : MachineData), QRep x → sE.regs (exQ x) () t)
    (hm : ∀ x : QX T, QRep x → mE (exQ x) () = f x.env) : (envTestA A f).Meets 0 l :=
  envTestA_of (n := 256) hP (Nat.le_refl _) (qC_of_eC (fun _ _ => ()) h (fun x _ t hx _ => hr x t hx) hn
    fun x _ _ hx _ => congrArg some (hm x hx).symm)

/-- **`nat_lit_ok`** at the arms' form. -/
theorem natLitA_of {T : Tables2} {l : Int64} (hP : PinsCIR A T) (h : natLitEC.Meets 0 l) :
    (envTestA A natLitSupported).Meets 0 l := by
  refine envTestA_of_eC hP h (by decide) (fun x t hx i hi => ?_)
    fun x hx => natLit_slots hx.img.wf hx.okv hx.pins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact slot_node hx .natName
  · exact slot_node hx .natZeroName
  · exact slot_node hx .natSuccName

/-- **`str_table_ok`** at the arms' form. -/
theorem strTableA_of {T : Tables2} {l : Int64} (hP : PinsCIR A T) (h : strTableC.Meets 0 l) :
    (envTestA A strTableOk).Meets 0 l :=
  envTestA_of_eC hP h (by decide) (fun _ _ hx => ⟨nnode_of_dec (slot_string hx.pins), nnode_of_dec (slot_stringOfByteArray hx.pins)⟩)
    fun _ hx => strTable_slots hx.img.wf hx.okv hx.pins

/-- **`byte_arr_ok`** at the arms' form. -/
theorem byteArrA_of {T : Tables2} {l : Int64} (hP : PinsCIR A T) (h : byteArrC.Meets 0 l) :
    (envTestA A byteArraySupported).Meets 0 l := by
  refine envTestA_of_eC hP h (by decide) (fun x t hx => ⟨fun i hi => ?_, hx.pins, foundDec_of hx.okv⟩) fun x hx => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact slot_node hx .natName
    · exact slot_node hx .natZeroName
    · exact slot_node hx .natSuccName
    · exact nnode_of_dec (slot_byteArray hx.pins)
    · exact nnode_of_dec (slot_byteArrayMk hx.pins)
    · exact nnode_of_dec (slot_array hx.pins)
    · exact nnode_of_dec (slot_arrayMk hx.pins)
    · exact nnode_of_dec (slot_uint8 hx.pins)
    · exact nnode_of_dec (slot_list hx.pins)
    · exact nnode_of_dec (slot_listNil hx.pins)
    · exact nnode_of_dec (slot_listCons hx.pins)
  · show (byteArrM x.st x.V x.hs).getD false = _
    rw [byteArr_slots hx.img.wf hx.okv hx.pins]; rfl

end

end ConLecheX86.F2.Prove.F9.Sg
