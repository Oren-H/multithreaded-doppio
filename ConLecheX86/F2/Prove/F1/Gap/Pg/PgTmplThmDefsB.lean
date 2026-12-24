import ConLecheX86.Hand.Prove.F1.PgTmplThmDefsB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplIeDefsB
import ConLecheX86.F2.Prove.F1.Gap.ListPack

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_app win_sub)
variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-- `thmImg_th` of the reader's cells, the maps' image as it is. -/
abbrev thmImg_th (wi : GImg) (lr : List (BitVec 64)) (f : BitVec 64) (W' : List (BitVec 64)) (n : Nat) : GImg := ⟨ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.thmImg_th wi.toLImg lr f W' n, wi.ids⟩

theorem pok_thm_th {x : RArgs V cap pre} {p : PState} {wi : GImg} {lr : List (BitVec 64)} {f : BitVec 64}
    {W' : List (BitVec 64)} {n : Nat} (h : POK V (W cap pre) p (qw V cap pre x (wiZ wi))) (hl : lr.length = 12)
    (hW : W'.length = (wiZ wi).c.LA.W.length) (hn : n ≤ W'.length) :
    POK V (W cap pre) p (qw V cap pre x (thmImg_th wi lr f W' n)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ha : (thmImg_th wi lr f W' n).c.OK := by
    obtain ⟨⟨_, a2⟩, a3⟩ := h4.areas
    refine ⟨⟨hn, ?_⟩, a3⟩
    show (wiZ wi).c.LA.b.toNat + 8 * W'.length < 2 ^ 64
    rw [hW]; exact a2
  have hw32 : (thmImg_th wi lr f W' n).c.LA.W.length < 2 ^ 32 := by
    show W'.length < 2 ^ 32
    rw [hW]; exact h4.lw32
  exact ⟨h1, h2, h3, { h4 with lr := hl, areas := ha, lw32 := hw32 }⟩

theorem pacc_thm_th {x : RArgs V cap pre} {B S : BitVec 64} {wi : GImg} {lr : List (BitVec 64)}
    {f : BitVec 64} {W' : List (BitVec 64)} {n : Nat} (h : PAcc V (W cap pre) B S (qw V cap pre x (wiZ wi)))
    (hW : W'.length = (wiZ wi).c.LA.W.length) :
    PAcc V (W cap pre) B S (qw V cap pre x (thmImg_th wi lr f W' n)) := by
  obtain ⟨h1, h2, h3, ⟨h4, a1, ⟨o1, o2, ⟨la1, la2⟩, o4⟩, a3⟩, hn⟩ := h
  refine ⟨h1, h2, h3, ⟨h4, a1, ⟨o1, o2, ⟨?_, la2⟩, o4⟩, a3⟩, hn⟩
  show WrOK (wiZ wi).c.LA.b (8 * W'.length)
  rw [hW]; exact la1

theorem zimg_thm_th {x : RArgs V cap pre} {t : MachineData} {wi : GImg} {lr : List (BitVec 64)}
    {f : BitVec 64} {W' : List (BitVec 64)} {n : Nat} (h : ZImg V cap pre x t (wiZ wi)) (hl : lr.length = 12)
    (hW : W'.length = (wiZ wi).c.LA.W.length) (hn : n ≤ W'.length) (hf : f.toNat ≤ (wiZ wi).c.fuel.toNat) :
    ZImg V cap pre x t (thmImg_th wi lr f W' n) :=
  ⟨pok_thm_th h.1 hl hW hn, pacc_thm_th h.2.1 hW, ⟨LKeepCB.transC h.2.2.1 ⟨⟨rfl, rfl, hf⟩, rfl, rfl, rfl, rfl⟩, h.2.2.2⟩⟩

/-- At a mismatch in a part: what the cut `rzf` asks of the state `s'` (the cells of the part with the fuel word
saved at slot 32), from the region's facts at `s`. -/
theorem rzf_pre_th {dc : Nat} {x : RArgs V cap pre} {t : MachineData} {wi : GImg} {s s' : MachineData}
    {as ps : List Nat} (h : HC_tie dc x t wi s) (lr : List (BitVec 64)) (f : BitVec 64) (hl : lr.length = 12)
    (hasl : as.length ≤ wi.c.LA.W.length) (hpsl : ps.length ≤ wi.c.LA.W.length)
    (hsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hbx : s'.regs.rbx = s.regs.rbx) (h12 : s'.regs.r12 = s.regs.r12) (hdf : s'.df = false) :
    FRegs V cap pre dc x t s' ∧
      ZImg V cap pre x t
        { thmImg_th wi lr f (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length with
          c := { (thmImg_th wi lr f (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length).c with
            fuel := (wiZ wi).c.fuel } } ∧
      x.fl = 0 ∧ s'.regs.rbx.toBitVec = x.base ∧ s'.regs.r12.toBitVec = 0#64 := by
  have h' := hc_mv_tie (s' := { s' with regs := { s'.regs with rbp := s.regs.rbp } }) h hsp h14 h15 hbx rfl h12 hdf
  have hW := thmW_len_th wi as ps hasl hpsl
  exact ⟨h'.1, zimg_thm_th (f := (wiZ wi).c.fuel) h.2.1 hl hW (by rw [hW]; exact hpsl) (Nat.le_refl _),
    h.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1⟩

/-- The region's goal from a point of the block `hTThm`: the rest `p` of the block, from the state `s` with the
memory `M`, reaches the head's end `T` or a cut below the measure of `tthm`. -/
def G_th (k : Nat) (room : Room) (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData)
    (T : MachineState → Prop) (p : Program) (s : MachineData) (M : SepProp) : Prop :=
  wpS p (fun s' => Runs (Host.addrOf (k + hEntryG.length +
      ConLecheX86.Hand.Prove.F1.PgTmplCode.hZero.length + hTInG.length +
      hTNumG.length + hTConstG.length +
      hTThmG.length)) s'
      ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    (fun a s' => Runs a s' ((zcuts V cap pre room dc x R ra t).Tgt (fun st => Runs st.pc st.data T) 90))
    s (Satisfies M)

/-- The line stands in the input's pieces, as the maps' image has them. -/
theorem ZImg.lineIn {x : RArgs V cap pre} {t : MachineData} {wi : GImg} (h : ZImg V cap pre x t wi) : LineIn wi.ids.cs x.base x.L := by
  rw [h.2.2.2.1.cs]; exact h.2.2.2.2

/-- A call's post with three ghost values in front of the frame: opened. -/
theorem wpS_open3_th {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop}
    {C : α → β → γ → SepProp} (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) := by
  simp only [sepExists_sepConj, sepConj_sepExists]
  refine wpS_ex_r3 fun a => wpS_ex_r3 fun b => wpS_ex_r3 fun c => ?_
  intro m hm
  have hm1 : m ⊨ ⌜φ a b c⌝ ∗ (A ∗ B ∗ (C a b c ∗ F)) := Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
  rw [pure_sepConj] at hm1
  obtain ⟨hh, ⟨hφ, hh1⟩, hh2⟩ := hm1
  exact h a b c hφ m ⟨hh, hh1, hh2⟩

/-! ## The rests of the block -/

/-- The rest of the block `hTThmG` after its call 2. -/
def rest3_th : Program := ⸨prog|
  movabsq $4189022123868430892, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  movl $1, %esi
  callq ps_id
  movq %rax, 16(%rbp)
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 40(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $58, 8(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 9(%rdx)
  jb pg_line__rezero_f
  leaq 9(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 48(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero_f
  leaq 1(%rdx), %rbx
  movq $19, 0(%rbp)
  jmp pg_line__end⸩

/-- The rest of the block `hTThmG` after its call 3. -/
def rest4_th3 : Program := ⸨prog|
  movq %rax, 16(%rbp)
  movabsq $4189022137156379180, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $48, 8(%rdx)
  jb pg_line__rezero_f
  leaq 8(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 40(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $58, 8(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 9(%rdx)
  jb pg_line__rezero_f
  leaq 9(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 48(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero_f
  leaq 1(%rdx), %rbx
  movq $19, 0(%rbp)
  jmp pg_line__end⸩

/-- The rest of the block `hTThmG` after its call 4. -/
def rest5_th : Program := ⸨prog|
  movq %rax, 40(%rbp)
  movabsq $2478516278289375788, %rcx
  cmpq %rcx, (%rdx)
  jne pg_line__rezero_f
  cmpb $58, 8(%rdx)
  jne pg_line__rezero_f
  cmpb $48, 9(%rdx)
  jb pg_line__rezero_f
  leaq 9(%rdx), %rdi
  movl $3, %esi
  callq ps_id
  movq %rax, 48(%rbp)
  cmpw $32125, (%rdx)
  jne pg_line__rezero_f
  leaq 1(%rdx), %rbx
  movq $19, 0(%rbp)
  jmp pg_line__end⸩

/-- **The statement of part 3** (`p3_thm`): from the state `s` after the second `pi_natlist` returned (the line
`{"thm":{"all":as,"levelParams":ps` read, `rdx` after it at `b`); LREC words 3, 4 = LISTBUF's base and `|ps|`,
LISTBUF with `as` then `ps` put at 0 and its top `|ps|`, the fuel word `f`, slot 32 = the fuel word at the head; the
rest of the block `hTThm` (`rest3_th`) reaches the head's end or a cut below `tthm`'s measure. -/
def P3_thm : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt code k) (room : Room) (dc : Nat)
    (_hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : GImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {aN pN as ps : List Nat} {a b : Nat} {f : BitVec 64},
    Win (bytesU x.L) 0 [123, 34, 116, 104, 109, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91] → 14 < a →
    parseValue (line (x.L.drop 14)) = some (.arr (aN.map NatList.numJ), line (x.L.drop a)) →
    Win (bytesU x.L) a [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91] → a + 15 < b →
    parseValue (line (x.L.drop (a + 15))) = some (.arr (pN.map NatList.numJ), line (x.L.drop b)) →
    0x0A#8 ∉ x.L.take b → (∀ v ∈ ps, v < 2 ^ 64) → StandsP wi.ids 1 pN ps →
    as.length ≤ wi.c.LA.W.length → ps.length ≤ wi.c.LA.W.length → f.toNat ≤ wi.c.fuel.toNat →
    s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 b →
    G_th k room dc x R ra t T rest3_th s (FMem32 V cap pre dc x R ra t (qw V cap pre x (thmImg_th wi
      (lrT_tie 0#64 0#64 0#64 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64) f
      (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length)) w16 w24 (wiZ wi).c.fuel
      s.regs.rsp.toBitVec)

/-- **The statement of part 5** (`p5_thm`): from the state `s` after the `ps_id` of the type returned `Ty` (the
line `{"thm":{"all":as,"levelParams":ps,"name":N,"type":Ty` read, `rdx` after it at `d`); LREC words 2, 3, 4 = `N`,
LISTBUF's base, `|ps|`, LISTBUF and the fuel word as in part 3; the rest of the block `hTThm` (`rest5_th`) reaches
the head's end or a cut below `tthm`'s measure. -/
def P5_thm : Prop :=
  ∀ {k : Nat} (_hk : XInfixAt code k) (room : Room) (dc : Nat)
    (_hid : psIdOpC.Meets dc (Kraken.Labels.label! "ps_id"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop}
    (_hlend : LendH V cap pre dc x R ra t T) (_hend : EndH R t T) (wi : GImg) (w16 w24 : BitVec 64)
    {s : MachineData} (_hc : HC_tie dc x t wi s)
    {aN pN as ps : List Nat} {a b c d N Ty : Nat} {f w2 : BitVec 64},
    Win (bytesU x.L) 0 [123, 34, 116, 104, 109, 34, 58, 123, 34, 97, 108, 108, 34, 58, 91] → 14 < a →
    parseValue (line (x.L.drop 14)) = some (.arr (aN.map NatList.numJ), line (x.L.drop a)) →
    Win (bytesU x.L) a [44, 34, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 34, 58, 91] → a + 15 < b →
    parseValue (line (x.L.drop (a + 15))) = some (.arr (pN.map NatList.numJ), line (x.L.drop b)) →
    Win (bytesU x.L) b [44, 34, 110, 97, 109, 101, 34, 58] → b + 8 < c →
    parseValue (line (x.L.drop (b + 8))) = some (.num (N : Int), line (x.L.drop c)) →
    skipWs (line (x.L.drop (b + 8))) = line (x.L.drop (b + 8)) →
    Win (bytesU x.L) c [44, 34, 116, 121, 112, 101, 34, 58] → c + 8 < d →
    parseValue (line (x.L.drop (c + 8))) = some (.num (Ty : Int), line (x.L.drop d)) →
    skipWs (line (x.L.drop (c + 8))) = line (x.L.drop (c + 8)) →
    0x0A#8 ∉ x.L.take d → (∀ v ∈ ps, v < 2 ^ 64) → StandsP wi.ids 1 pN ps →
    as.length ≤ wi.c.LA.W.length → ps.length ≤ wi.c.LA.W.length → f.toNat ≤ wi.c.fuel.toNat →
    StW wi 1 N w2 → StW wi 3 Ty s.regs.rax.toBitVec → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 d →
    G_th k room dc x R ra t T rest5_th s (FMem32 V cap pre dc x R ra t (qw V cap pre x (thmImg_th wi
      (lrT_tie 0#64 0#64 w2 (wiZ wi).c.LA.b (BitVec.ofNat 64 ps.length) 0#64 0#64) f
      (NatList.put (NatList.put (wiZ wi).c.LA.W 0 as) 0 ps) ps.length)) w16 w24 (wiZ wi).c.fuel
      s.regs.rsp.toBitVec)

end ConLecheX86.F2.Prove.F1.Gap.PgL
