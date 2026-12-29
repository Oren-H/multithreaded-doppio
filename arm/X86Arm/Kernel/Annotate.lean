import X86Arm.Translate
import Std.Data.HashMap

/-!
# The live flags of a program

`analyse` finds the flags that are live before each directive and at each label. Nothing here is trusted or proved: the
translator refuses a wrong annotation.
-/

namespace X86Arm

instance : Inhabited XDir := ⟨.label ""⟩

/-- The flags an instruction reads. -/
def uses {w} : XOp w → Live
  | .jcc cc _ | .setcc cc _ | .cmovcc cc _ _ => ((cond cc).map (·.1)).getD .none
  | .adc _ _ | .sbb _ _ => { cf := true }
  | _ => .none

/-- The flags that stay as they were. -/
def keeps {w} (live : Live) : XOp w → Live
  | .add .. | .adc .. | .sub .. | .sbb .. | .cmp .. | .neg .. | .test .. | .and .. | .or .. | .xor .. | .imul .. |
    .mul .. | .bsr .. | .div .. | .shl _ (.imm8 _) | .shr _ (.imm8 _) | .sar _ (.imm8 _) | .ret => .none
  | .inc .. | .dec .. => { cf := live.cf }
  | _ => live

def liveIn (L : LabelLive) (live : Live) : XDir → Live
  | .instr (.regular _ _ op) =>
    let t (l : String) := (L l).getD .none
    match op with
    | .jcc _ l => (uses op).union (live.union (t l))
    | .jmp (.rel (.sub (.label l) _)) => t l
    | .call (.rel (.sub (.label l) _)) => t l
    | op => (uses op).union (keeps live op)
  | .label _ => live
  | _ => .none

/-- Backwards over the program until nothing changes. -/
partial def analyse (p : Array XDir) (L : Std.HashMap String Live) : Array Live × Std.HashMap String Live := Id.run do
  let mut m := L
  let mut out := Array.replicate p.size Live.none
  let mut live := Live.none
  for j in [0:p.size] do
    let i := p.size - 1 - j
    live := liveIn (m[·]?) live p[i]!
    out := out.set! i live
    if let .label l := p[i]! then m := m.insert l live
  if m.toList.all fun (l, f) => L[l]? == some f then (out, m) else analyse p m

end X86Arm
