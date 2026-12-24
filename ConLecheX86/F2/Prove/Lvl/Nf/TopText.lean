import ConLecheX86.F2.Prove.Lvl.Nf.Top
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf.Top

variable [XHost]

omit [XHost] in
set_option maxRecDepth 100000 in
/-- The text's file is its eight routines in this order. -/
theorem code_eq_text : ConLecheX86.Text.Version29.fn.lvl_nf =
    code ++ (Nf.Go.code ++ (Nf.Side.code ++ (Nf.Have.code ++ (Nf.Get.code ++ (Nf.Add.code ++ (Nf.Ins.code ++ Nf.Below.code)))))) := by rfl

/-- The seven inner routines stand behind the first one. -/
theorem placed {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.lvl_nf k) :
    XInfixAt code k ∧ (∃ j, XInfixAt Nf.Go.code j) ∧ (∃ j, XInfixAt Nf.Side.code j) ∧ (∃ j, XInfixAt Nf.Have.code j) ∧ (∃ j, XInfixAt Nf.Get.code j) ∧ (∃ j, XInfixAt Nf.Add.code j) ∧
      (∃ j, XInfixAt Nf.Ins.code j) ∧ ∃ j, XInfixAt Nf.Below.code j := by
  rw [code_eq_text] at hk
  have h1 := hk.append_right
  have h2 := h1.append_right
  have h3 := h2.append_right
  have h4 := h3.append_right
  have h5 := h4.append_right
  have h6 := h5.append_right
  exact ⟨hk.append_left, ⟨_, h1.append_left⟩, ⟨_, h2.append_left⟩, ⟨_, h3.append_left⟩, ⟨_, h4.append_left⟩, ⟨_, h5.append_left⟩, ⟨_, h6.append_left⟩, ⟨_, h6.append_right⟩⟩

/-- **`lvl_nf` in the text meets its contract**, at `lvl_nf_go`'s. -/
theorem lvl_nf_meets_of {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.lvl_nf k) (hgo : goC.Meets (Kraken.Labels.label! "lvl_nf_go")) :
    (FormC.formC FormC.nfNeed nfCode).Meets 0 (Kraken.Labels.label! "lvl_nf") := by
  obtain ⟨h, -, -, -, -, -, -, ⟨_, hb⟩⟩ := placed hk
  exact lvl_nf_meets_code h hgo (Nf.Below.below_meets hb)

end ConLecheX86.F2.Prove.Lvl.Nf.Top

namespace ConLecheX86.F2.Prove.Lvl.Nf

/-- **`lvl_nf` in the text meets its contract.** -/
theorem lvl_nf_meets [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.lvl_nf k) : (FormC.formC FormC.nfNeed Level.Nf.nfCode).Meets 0 (Kraken.Labels.label! "lvl_nf") := by
  obtain ⟨-, ⟨_, hgo⟩, ⟨_, hsi⟩, ⟨_, hha⟩, ⟨_, hge⟩, ⟨_, had⟩, ⟨_, hin⟩, -⟩ := Top.placed hk
  have hget := get_meets hge
  have hins := Ins.ins_meets hin
  exact Top.lvl_nf_meets_of hk (go_meets_of hgo hget (Have.have_meets hha hget) (Side.side_meets hsi) hins (Add.add_meets had hins))

end ConLecheX86.F2.Prove.Lvl.Nf
