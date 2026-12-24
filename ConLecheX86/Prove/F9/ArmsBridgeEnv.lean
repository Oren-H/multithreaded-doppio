import ConLecheX86.Prove.F9.ArmsWholeStated
import ConLecheX86.Prove.F9.LpsNodup
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.Env.InstallQuot
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Prove.F9.ArmsRoom

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole

namespace ConLecheX86.Prove.F9.Arms.BridgeEnv

open ConLecheX86.Prove.F9.Arms.Whole
open ConLecheX86.Prove.View
open ConLecheX86.Prove.Store (StoreCells StoreImgOK StoreAcc StoreImg)
open ConLecheX86.Prove.Env (EnvCells EnvRep CRecAt EnvAcc EnvImg FindArgs)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd LpsAt u32At lpsWords)

variable [XHost] (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB) {l : Int64}

/-! ## The consequence rule with the inner contract's `res` in the post step -/

/-! ## The arms' post, built from the model's answer -/

/-! ## The view's pure part, read off the pre -/

/-! ## env_find -/

/-! ## lps_nodup -/

omit [XHost] in
/-- A word of the slice is the word of the whole list. -/
theorem getD_slice (ws : List (BitVec 64)) (l k j : Nat) (hj : j < k) :
    ((ws.drop l).take k).getD j 0#64 = ws.getD (l + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos hj]

omit [XHost] in
/-- lps_nodup's answer: `rax = 1` or `0` as `b`, so `eax ≠ 0` exactly when `b`. -/
theorem resZ_of_if {s : MachineData} {b : Bool} (h : s.regs.rax.toBitVec = (if b then 1#64 else 0#64)) :
    (s.regs.rax.toBitVec.setWidth 32 ≠ 0#32) ↔ b = true := by
  rw [h]; cases b <;> decide

/-! ## `env_install_quot`: the bridge under the three open hypotheses -/

end ConLecheX86.Prove.F9.Arms.BridgeEnv
