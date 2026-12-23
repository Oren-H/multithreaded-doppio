import ConLecheX86.F2.Prove.F9.Sg.LiftTest
import ConLecheX86.F2.Prove.Env.FieldTest
import ConLecheX86.F2.Prove.F11.G0.DropVars

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.F2.Prove.Env.Tests
open ConLecheX86.F2.Prove.F11.G0.DropVars (node_lt32)

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

/-- The type of the first field in a table that the view finds is a term of the store. -/
theorem bodyOK_of_rep {T : Tables2} {x : QX T} (hrep : QRep x) {h : Handle} {N : Name}
    (hN : x.st.decodeN h = some N) : BodyOK x.st x.V h := by
  intro e he
  unfold EnvV.findProjV at he
  cases ht : x.V.findTableV x.st h with
  | none => simp only [ht] at he; cases he
  | some t =>
    simp only [ht] at he
    split at he
    · rename_i h0
      have hlen : 0 < t.bodies.size := Nat.lt_of_lt_of_le h0 (bodiesOK_of_rep hrep.env h t ht)
      obtain ⟨tE, htE⟩ := Option.isSome_iff_exists.mp
        ((ConLecheX86.Link.IP.findTableV_dec hrep.img.wf hrep.okv hN).2 t ht)
      obtain ⟨-, -, -, -, -, hb⟩ := ConLecheX86.Link.ProjH.decPT_inv htE
      obtain ⟨E, hE⟩ := ConLecheX86.Link.ProjH.mapM_some_of_mem hb (Array.getElem_mem_toList hlen)
      refine viewE_of_decodeE (E := E) ?_
      rw [← Option.some.inj he]
      show x.st.decodeE (t.bodies.getD 0 0) = some E
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlen]
      exact hE
    · cases he

/-- The arguments of `field0_ok` over the cells, from those at the arms' form. -/
def fldA (a : F0Args) : FldA :=
  ⟨a.T, a.p, a.b, match a.body with
    | .inl _ => 1
    | .inr _ => 0⟩

variable [XHost] {A : ArmsIR}

/-- **`field0_ok`** at the arms' form. -/
theorem field0A_of_eC {T : Tables2} {l : Int64} (hP : PinsCIR A T) (h : fieldC.Meets 0 l) : (field0A A).Meets 0 l := by
  refine field0A_of (n := 16) hP (by decide) (qC_of_eC (fun _ a => fldA a) h ?_ (Nat.le_refl _) ?_)
  · intro x a t hrep ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨vT, hvT⟩ := nnode_of_dec h2
    have hT : a.T < 2 ^ 32 := node_lt32 hrep.img.wf hvT
    have hb : a.b < 2 ^ 32 := by
      cases hbd : a.body with
      | inl B =>
        rw [hbd] at h6
        obtain ⟨v, hv⟩ := nnode_of_dec h6.2
        exact node_lt32 hrep.img.wf hv
      | inr E =>
        rw [hbd] at h6
        obtain ⟨v, hv⟩ := enode_of_isSome (Option.isSome_iff_exists.mpr ⟨E, h6.2⟩)
        exact node_lt32 hrep.img.wf hv
    refine ⟨?_, ⟨vT, hvT⟩, ?_, ?_, ?_, typeOK_of_rep hrep a.T, bodyOK_of_rep hrep h2⟩
    · show t.regs.rdi.toBitVec.toNat % 2 ^ 32 = a.T
      rw [h1]; exact Nat.mod_eq_of_lt hT
    · show t.regs.rsi.toBitVec.toNat % 2 ^ 32 = a.p
      rw [h3, BitVec.toNat_ofNat]; omega
    · show t.regs.rdx.toBitVec.toNat % 2 ^ 32 = a.b
      rw [h5]; exact Nat.mod_eq_of_lt hb
    · show t.regs.rcx.toBitVec.toNat % 2 ^ 32 = (fldA a).k
      unfold fldA
      cases hbd : a.body with
      | inl B => rw [hbd] at h6; rw [h6.1]; rfl
      | inr E => rw [hbd] at h6; rw [h6.1]; rfl
  · intro x a t hrep ⟨h1, h2, h3, h4, h5, h6⟩
    have hB := bodiesOK_of_rep hrep.env
    show some (byteFieldOk x.env a.N a.p a.test) = some (fieldM x.st x.V a.T a.p a.b (fldA a).k)
    unfold fldA F0Args.test
    cases hb : a.body with
    | inl B =>
      rw [hb] at h6
      exact congrArg some (fieldM_app hrep.img.wf hrep.okv hB h2 h6.2 a.p (k := 1) (by decide)).symm
    | inr E =>
      rw [hb] at h6
      exact congrArg some (fieldM_term hrep.img.wf hrep.okv hB h2 h6.2 a.p).symm

end

end ConLecheX86.F2.Prove.F9.Sg
