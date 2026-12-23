import ConLecheX86.F2.Prove.F5.InstLiftGoEModel
import ConLecheX86.F2.Prove.F5.InstLiftGoStep
import ConLecheX86.F2.Prove.F5.InstLiftGoROut
import ConLecheX86.Prove.F5.InstLiftGoRBvar
import ConLecheX86.Prove.F5.InstLiftGoRMiss
import ConLecheX86.F2.Prove.F5.InstLiftGoRApp
import ConLecheX86.F2.Prove.F5.InstLiftGoRProj

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift

/-- The machine with the depth `satLbr` in `rsi`: what `inst_lift_go` says of its key and its slot is said of the edge walk's at
`atSat t`. -/
def atSat (t : MachineData) : MachineData := { t with regs := { t.regs with rsi := 65535 } }

theorem atSat_rsi (t : MachineData) : (atSat t).regs.rsi.toBitVec.toNat = satLbr := by
  show (65535 : UInt64).toBitVec.toNat = satLbr
  decide

end ConLecheX86.F2.Prove.F5.InstLift

namespace ConLecheX86.F2.Prove.F5.InstLift.Go.E

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

/-- The key of a visit at the depth `satLbr`. -/
def eKey (t : MachineData) : BitVec 64 := keyOf (atSat t)

/-- The visit's slot address without kind 4's offset. -/
def eSlot {V : Tables2} (x : GoArgs V) (t : MachineData) : BitVec 64 := slotAddr x (atSat t)

/-- The visit's slot in the area. -/
def eIx (t : MachineData) : Nat := slotIx (atSat t)

variable [XHost]

/-- The registers at a cut (`n` bytes pushed) and the entry's facts (`Go.Frame` at the depth `satLbr`). -/
def Frame {V : Tables2} (m dd : Nat) (x : GoArgs V) (t : MachineData) (n : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 n ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat ∧ 48 + m ≤ x.lim.toNat ∧
  hOf t < 2 ^ 32 ∧ (x.st.decodeE (hOf t)).isSome ∧ lbrCut x.st (hOf t) satLbr = false ∧
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ WrOK x.wbase (8 * aWords) ∧
  x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StackOK dd t ∧ StoreImgOK2 x.st x.img ∧ dd < 2 ^ 64 ∧
  (4 * x.cs.length ≤ x.top.toNat ∧ x.cs.length < 2 ^ 32) ∧ (∀ c ∈ x.cs, (x.st.decodeE c.toNat).isSome) ∧
  RdOK (x.top - BitVec.ofNat 64 (4 * x.cs.length)) (4 * x.cs.length) ∧
  LS.OK x t.regs.r14.toBitVec (LS.ofArgs x)

/-- The five words pushed below the return cell: key, slot address, the caller's rbx rbp r12. -/
def Pushed {V : Tables2} (x : GoArgs V) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ eKey t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ eSlot x t) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec)

/-- The memory at a cut below the frame. -/
def Mem {V : Tables2} (dd : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t ∗
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 40) ∗ (LSCells x t ls ∗ R)

inductive Cut (V : Tables2)
  | entry
  | bvar
  | miss
  | app (f a : Nat)
  | appF (f a : Nat) (ls : LS V)
  | appA (f a f' : Nat) (st1 : Store) (ls : LS V)
  | bin (ty b : Nat)
  | binT (ty b : Nat) (ls : LS V)
  | lett (ty v b : Nat)
  | letT (ty v b : Nat) (ls : LS V)
  | letV (ty v b ty' : Nat) (st1 : Store) (ls : LS V)
  | proj (sn i e : Nat)
  | projE (sn i e : Nat) (ls : LS V)
  | out (r : Nat) (ls : LS V)

/-- The registers of an arm's cut: the frame, `rbx` = h. -/
def Arm {V : Tables2} (m dd : Nat) (x : GoArgs V) (t : MachineData) (s : MachineData) : Prop :=
  Frame m dd x t 40 s ∧ s.regs.rbx.toBitVec.toNat = hOf t

/-- The registers at `entry`, `bvar`, `miss`: the argument registers and the callee-saved ones as at the entry. -/
def Top0 (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
    s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s

/-- What the cuts before the guard know of the call. -/
def Call {V : Tables2} (m dd : Nat) (x : GoArgs V) (t : MachineData) : Prop :=
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (instLiftGoEC V m dd).args x t ∧ (instLiftGoEC V m dd).acc x t ∧
    StackOK dd t ∧ dd < 2 ^ 64

def cuts (V : Tables2) (m dd : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V) where
  lab
    | .entry => "inst_lift_go_e" | .bvar => "inst_lift_go_e__bvar" | .miss => "inst_lift_go_e__miss"
    | .app .. => "inst_lift_go_e__app" | .appF .. => "inst_lift_go_e__app_f" | .appA .. => "inst_lift_go_e__app_a"
    | .bin .. => "inst_lift_go_e__bin" | .binT .. => "inst_lift_go_e__bin_t"
    | .lett .. => "inst_lift_go_e__let" | .letT .. => "inst_lift_go_e__let_t" | .letV .. => "inst_lift_go_e__let_v"
    | .proj .. => "inst_lift_go_e__proj" | .projE .. => "inst_lift_go_e__proj_e" | .out .. => "inst_lift_go_e__out"
  pre
    | .entry => fun s => s = t ∧ t.df = false ∧ Call m dd x t
    | .bvar => fun s => Top0 t s ∧ Call m dd x t ∧ ∃ j, x.st.viewE? (hOf t) = some (.bvar j)
    | .miss => fun s => Top0 t s ∧ Call m dd x t ∧ s.regs.rdx.toBitVec = eKey t ∧ s.regs.rcx.toBitVec = eSlot x t ∧
        ∃ v, x.st.viewE? (hOf t) = some v ∧ tagOf (.e v) ≠ 1
    | .app f a => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.app f a)
    | .appF f a ls => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.app f a) ∧
        ilwE x.vs f satLbr x.st = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .appA f a f' st1 ls => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.app f a) ∧
        ilwE x.vs f satLbr x.st = some (f', st1) ∧ s.regs.r12.toBitVec.toNat = f' ∧
        ilwE x.vs a satLbr st1 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        (ls.st.decodeE f').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .bin ty b => fun s => Arm m dd x t s ∧
        (x.st.viewE? (hOf t) = some (.lam ty b) ∨ x.st.viewE? (hOf t) = some (.forallE ty b))
    | .binT ty b ls => fun s => Arm m dd x t s ∧
        (x.st.viewE? (hOf t) = some (.lam ty b) ∨ x.st.viewE? (hOf t) = some (.forallE ty b)) ∧
        ilwE x.vs ty satLbr x.st = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .lett ty v b => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b)
    | .letT ty v b ls => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧
        ilwE x.vs ty satLbr x.st = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .letV ty v b ty' st1 ls => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.letE ty v b) ∧
        ilwE x.vs ty satLbr x.st = some (ty', st1) ∧ s.regs.r12.toBitVec.toNat = ty' ∧
        ilwE x.vs v satLbr st1 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        (ls.st.decodeE ty').isSome ∧ LS.OK x t.regs.r14.toBitVec ls
    | .proj sn i e => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.proj sn i e)
    | .projE sn i e ls => fun s => Arm m dd x t s ∧ x.st.viewE? (hOf t) = some (.proj sn i e) ∧
        ilwE x.vs e satLbr x.st = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
    | .out r ls => fun s => Frame m dd x t 40 s ∧
        ilw x.vs (hOf t) satLbr x.st = some (r, ls.st) ∧ s.regs.rax.toBitVec.toNat = r ∧ r < 2 ^ 32 ∧
        LS.OK x t.regs.r14.toBitVec ls
  mem
    | .entry | .bvar | .miss => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (LSCells x t (LS.ofArgs x) ∗ R))
    | .app .. | .bin .. | .lett .. | .proj .. => fun _ => SepProp.Satisfies (Mem dd x R ra t (LS.ofArgs x))
    | .appF _ _ ls | .appA _ _ _ _ ls | .binT _ _ ls | .letT _ _ _ ls | .letV _ _ _ _ _ ls | .projE _ _ _ ls
    | .out _ ls => fun _ => SepProp.Satisfies (Mem dd x R ra t ls)
  meas
    | .entry => fun _ => 30 | .bvar => fun _ => 29 | .miss => fun _ => 28
    | .app .. => fun _ => 20 | .bin .. => fun _ => 20 | .lett .. => fun _ => 20 | .proj .. => fun _ => 20
    | .appF .. => fun _ => 15 | .letT .. => fun _ => 15
    | .appA .. => fun _ => 10 | .letV .. => fun _ => 10 | .binT .. => fun _ => 10 | .projE .. => fun _ => 10
    | .out .. => fun _ => 1

/-! ## Facts the regions share -/

/-- **The frame at a cut with `n` bytes pushed**, from the call's facts past the guard. -/
theorem frame_of {V : Tables2} {m dd n : Nat} {x : GoArgs V} {t s : MachineData}
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 n) (h13 : s.regs.r13 = t.regs.r13)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hc : Call m dd x t) (hle : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat) : Frame m dd x t n s := by
  obtain ⟨hal, ⟨hok, hvok, hrdi, hdec, hcut, htop, hcs, hwl, hwb, hmo, hsl, hlim48, hlimr⟩, ⟨hacc, hvacc, hwacc, hracc⟩,
    hstk, hdd⟩ := hc
  exact ⟨hsp, h13, h14, h15, hdf, hk, hal, hle, hlimr hle, hlim48, hrdi, hdec, hcut, hacc, hwacc, hwb, hstk, hok, hdd,
    htop, hcs, hracc, Go.LS.OK.ofArgs hok hvok hvacc hwl hmo hsl⟩

/-- **The post of `inst_lift_go_e`** from the ghost values, the facts and the cells. -/
theorem post_of {V : Tables2} {m dd : Nat} {x : GoArgs V} {t st : MachineData} {ls : LS V}
    (hrun : ilw x.vs (hOf t) satLbr x.st = some (st.regs.rax.toBitVec.toNat, ls.st)) (hls : LS.OK x t.regs.r14.toBitVec ls) :
    LSCells x t ls ⊢ (instLiftGoEC V m dd).post x t.noMem st.noMem :=
  Entails.sepExists_right ls.st (Entails.sepExists_right ls.img (Entails.sepExists_right ls.vi
    (Entails.sepExists_right ls.gen (Entails.sepExists_right ls.ws (SepProp.pure_intro
      ⟨hrun, hls.img, hls.vok, hls.vacc, hls.grow, hls.len, hls.memo, hls.stamps, hls.live⟩)))))

/-- **A give-up**: the contract's end. -/
theorem go_end {V : Tables2} {m dd : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    (instLiftGoEC V m dd).Outcome dd x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

/-- **A return**: the return cell and the reservation back, the post beside `R`. -/
theorem go_ret {V : Tables2} {m dd : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((instLiftGoEC V m dd).post x t.noMem st.noMem ∗ R))) :
    (instLiftGoEC V m dd).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

end ConLecheX86.F2.Prove.F5.InstLift.Go.E
