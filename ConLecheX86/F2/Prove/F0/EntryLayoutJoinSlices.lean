import ConLecheX86.F2.Prove.F0.EntryLayoutJoinCode
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F0.LayoutVals
import ConLecheX86.Prove.F0.LayoutFacts
import ConLecheX86.Hand.Prove.F0.BindIdx
import ConLecheX86.Hand.PinTie.KRfl
import X86WP.Heap.Words

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb xOf logOf cellsAt hotLimit)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM lgSideM)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F0.LayoutM (lgXM lgPairM lgT2M lgT1M limOf)
open ConLecheX86.F2.Prove.F0.LayoutCapM
open ConLecheX86.F2.Prove.F0.LayoutJoinM
open ConLecheX86.Hand.Prove.F0.MemoLayout (lgInstM IM_LOG16)
open ConLecheX86.F2.Prove.F0.TappLimit (tappLimit)
open ConLecheX86.Hand.Prove.F0.LxLayout (lxWordsM)
open ConLecheX86.Hand.Prove.F0.BindIdx (bindWordsM)
open ConLecheX86.Hand.Prove.F0.PwmWords (pwmWordsM)
open ConLecheX86.Hand.Prove.F0.AskWords (askWordsM)
open ConLecheX86.Hand.Prove.F0.Pair2Words (pair2WordsM roomNumW)
open ConLecheX86.Hand.Prove.F0.XlimWord (xlWordsM S_XMLIM xlimS)

namespace ConLecheX86.F2.Prove.F0.LayoutJoin

/-- The value at offset `o` of a word list (`0` if none). -/
def lk (l : List (Nat × BitVec 64)) (o : Nat) : BitVec 64 := (l.lookup o).getD 0

/-- The offsets `os` with the values of `l`. -/
def wsT (os : List Nat) (l : List (Nat × BitVec 64)) : List (Nat × BitVec 64) := os.map fun o => (o, lk l o)

/-- The contract's words on the full path (`writesJoinB` at the full map, `S_SMALL` = 0). -/
def lF (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  writesM full W inl ++ newWordsM full W (nb 0) ++ memoWordsM full W inl ++ f2WordsM full W inl ++
    imWordsM full W inl ++ lxWordsM full W inl ++ bindWordsM full W inl ++ appWordsM full ++
    pwmWordsM full W inl ++ askWordsM full W inl ++ fstWordsM full inl ++ pair2WordsM full W inl ++ xlWordsM full inl

/-- The contract's words on the small path (`writesJoinB` at the small map, `S_SMALL` = 1). -/
def lS (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  writesM (small L) W inl ++ newWordsM (small L) W (nb 1) ++ memoWordsM (small L) W inl ++ f2WordsM (small L) W inl ++
    imWordsM (small L) W inl ++ lxWordsM (small L) W inl ++ bindWordsM (small L) W inl ++ appWordsM (small L) ++
    pwmWordsM (small L) W inl ++ askWordsM (small L) W inl ++ fstWordsM (small L) inl ++ pair2WordsM (small L) W inl ++ xlWordsM (small L) inl

open X86WP.Loop in
/-- What every chunk keeps: the registers the rest of the text reads, the saved registers, `rsp`, DF, `Kept`. -/
def Keeps (s s' : MachineData) : Prop :=
  s'.regs.r10 = s.regs.r10 ∧ s'.regs.r11 = s.regs.r11 ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧
  s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧ s'.regs.r12 = s.regs.r12 ∧ s'.regs.r13 = s.regs.r13 ∧
  s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ Kept s s'

theorem Keeps.trans {a b c : MachineData} (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, k1, k2, k3, k4⟩ := h1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, l1, l2, l3, l4⟩ := h2
  exact ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6, f7.trans e7,
    f8.trans e8, f9.trans e9, f10.trans e10, l1.trans k1, l2.trans k2, l3.trans k3, l4.trans k4⟩

/-- `Keeps` for the end state of a chunk as the stepper writes it (a record whose kept fields are those of `s`). -/
theorem keeps_of (s : MachineData) {rax rcx rdx rsi rdi r8 r9 : UInt64} {zm : RegZmms} {st : StatusFlags}
    {dm : DataMem} :
    Keeps s { regs := { rax := rax, rbx := s.regs.rbx, rcx := rcx, rdx := rdx, rsi := rsi, rdi := rdi,
                        rsp := s.regs.rsp, rbp := s.regs.rbp, r8 := r8, r9 := r9, r10 := s.regs.r10,
                        r11 := s.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14,
                        r15 := s.regs.r15 },
              zmms := zm, status := st, df := s.df, dmem := dm } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The full path's 132 stores, in the text's order (a word stored twice is named at its first store). -/
def offsF : List Nat := [72, 80, 88, 2048, 2056, 2104, 2112, 128, 136, 144, 160, 152, 2064, 2304, 2312, 2320, 192, 200, 2328, 2336, 208, 224, 216, 2072, 256, 264, 2344, 2352, 272, 288, 280, 2080, 320, 328, 336, 352, 2088, 3704, 880, 560, 568, 584, 1496, 1504, 1512, 1528, 1536, 1544, 1552, 1568, 1576, 3688, 3864, 3856, 896, 592, 600, 1480, 656, 664, 1488, 608, 616, 624, 632, 640, 648, 3592, 3600, 3624, 3616, 904, 912, 920, 3608, 3632, 888, 552, 928, 384, 544, 1392, 1400, 1448, 712, 672, 720, 680, 688, 744, 1224, 752, 760, 768, 776, 784, 792, 800, 808, 816, 824, 832, 1616, 1232, 936, 944, 952, 1024, 1032, 1040, 1072, 1080, 1096, 1112, 1128, 1192, 1608, 840, 1248, 1264, 1256, 1272, 1216, 56, 2144, 2192, 2152, 2160, 2168, 2176, 4048, 2184]

/-- The small path's 132 stores, in the text's order (a word stored twice is named at its first store). -/
def offsSm : List Nat := [2192, 2144, 1072, 2160, 80, 88, 1024, 1032, 1040, 1608, 72, 2048, 2056, 2104, 2112, 2184, 128, 136, 144, 160, 152, 2064, 2304, 2312, 2320, 192, 200, 2072, 2328, 2336, 208, 224, 216, 256, 264, 2080, 2344, 2352, 272, 288, 280, 320, 328, 336, 352, 2088, 3704, 880, 560, 568, 584, 1496, 1504, 1512, 1528, 1536, 1544, 1552, 1568, 1576, 3688, 3864, 3856, 896, 592, 600, 1480, 656, 664, 1488, 608, 616, 624, 632, 640, 648, 3592, 3600, 3624, 3616, 904, 912, 920, 3608, 3632, 888, 552, 2152, 928, 384, 544, 1392, 1400, 1448, 712, 672, 720, 680, 688, 2168, 744, 1224, 752, 760, 768, 776, 784, 792, 800, 808, 816, 824, 832, 1616, 2176, 1232, 936, 944, 952, 1080, 1096, 1112, 1128, 1192, 840, 1248, 1264, 1256, 1272, 1216, 56, 4048]

/-- The contract's 132 offsets, in the contract's order (`writesJoinB`). -/
def offsJ : List Nat := [72, 80, 2048, 2056, 2104, 2112, 128, 136, 144, 160, 152, 2064, 192, 200, 208, 224, 216, 2072, 256, 264, 272, 288, 280, 2080, 320, 328, 336, 352, 2088, 880, 560, 568, 584, 896, 592, 600, 608, 616, 624, 632, 640, 648, 904, 912, 920, 888, 552, 928, 384, 544, 1392, 1400, 1448, 712, 672, 720, 680, 688, 744, 1224, 752, 760, 768, 776, 784, 792, 800, 808, 816, 824, 832, 1616, 1232, 936, 944, 952, 1024, 1032, 1040, 1072, 1080, 1096, 1112, 1128, 1192, 1608, 840, 1248, 1264, 1256, 1272, 1216, 56, 2144, 2152, 2160, 2168, 2176, 2184, 2192, 1480, 656, 664, 1488, 2304, 2312, 2320, 1496, 1504, 1512, 1528, 1536, 1544, 1552, 1568, 3592, 3600, 3624, 3616, 3608, 3632, 2328, 2336, 2344, 2352, 88, 1576, 3688, 3704, 3864, 3856, 4048]

#kernel_rfl lF_offs_fn (fun (W : BitVec 64) (inl : Nat) => (lF W inl).map Prod.fst) (fun (_ : BitVec 64) (_ : Nat) => offsJ)
theorem lF_offs (W : BitVec 64) (inl : Nat) : (lF W inl).map Prod.fst = offsJ := congrFun (congrFun lF_offs_fn W) inl
#kernel_rfl lS_offs_fn (fun (W : BitVec 64) (inl L : Nat) => (lS W inl L).map Prod.fst) (fun (_ : BitVec 64) (_ _ : Nat) => offsJ)
theorem lS_offs (W : BitVec 64) (inl L : Nat) : (lS W inl L).map Prod.fst = offsJ := congrFun (congrFun (congrFun lS_offs_fn W) inl) L
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem offsJoinB_lit : offsJoinB = offsJ := rfl
set_option maxRecDepth 100000 in
theorem offsJ_nodup : offsJ.Nodup := by decide
set_option maxRecDepth 100000 in
theorem offsJ_permF : offsJ.Perm offsF := by decide
set_option maxRecDepth 100000 in
theorem offsJ_permS : offsJ.Perm offsSm := by decide
set_option maxRecDepth 4000 in
theorem offsF_length : offsF.length = 132 := rfl
set_option maxRecDepth 4000 in
theorem offsSm_length : offsSm.length = 132 := rfl

/-- The slice `a ..< a + n` of a path's words. -/
def slF (a n : Nat) (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) := ((wsT offsF (lF W inl)).drop a).take n
def lSv (v W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) := (lS W inl L).map fun p => if p.1 = 1072 then (1072, v) else p
def slS (a n : Nat) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) := ((wsT offsSm (lSv (nb (smIdmap L)) W inl L)).drop a).take n
/-- The words that the last chunk leaves alone: all but the third and the last. -/
def slRest (l : List (Nat × BitVec 64)) : List (Nat × BitVec 64) := (wsT offsSm l).take 2 ++ ((wsT offsSm l).drop 3).take 128
/-- The same offsets before the stores: any old values. -/
def olF (a n : Nat) (old : Nat → BitVec 64) : List (Nat × BitVec 64) := ((offsF.drop a).take n).map fun o => (o, old o)
def olS (a n : Nat) (old : Nat → BitVec 64) : List (Nat × BitVec 64) := ((offsSm.drop a).take n).map fun o => (o, old o)

/-! ## The u32 at `S_HSAT` and the numbered walk's step, stored one after the other -/

/-- The u32 at `S_HSAT` and the 64-bit word at `S_WN_D1`. -/
def satC (S : BitVec 64) (g : BitVec 32) (d : BitVec 64) : SepProp := u32At S S_HSAT g ∗ cellsAt S [(S_WN_D1, d)]

theorem satC_halves (S : BitVec 64) (g : BitVec 32) (d : BitVec 64) :
    satC S g d = ((S + 2360#64) ↦₃₂ g) ∗ ((S + 3648#64) ↦₃₂ d.extractLsb' 0 32) ∗ ((S + 3652#64) ↦₃₂ d.extractLsb' 32 32) := by
  have e : S + 3648#64 + 4#64 = S + 3652#64 := by rw [BitVec.add_assoc]; rfl
  show ((S + 2360#64) ↦₃₂ g) ∗ (((S + 3648#64) ↦₆₄ d) ∗ emp) = _
  rw [sepConj_emp, pointsTo64_halves, e]

theorem satC_old (S : BitVec 64) (g : BitVec 32) :
    satC S g 0#64 = ((S + 2360#64) ↦₃₂ g) ∗ ((S + 3648#64) ↦₃₂ 0#32) ∗ ((S + 3652#64) ↦₃₂ 0#32) := satC_halves S g _

theorem satC_new (S : BitVec 64) (g : BitVec 32) :
    satC S g 4294967296#64 = ((S + 2360#64) ↦₃₂ g) ∗ ((S + 3648#64) ↦₃₂ 0#32) ∗ ((S + 3652#64) ↦₃₂ 1#32) := satC_halves S g _

/-! ## The room and the number of the pairs' second home, stored one after the other -/

/-- An 8-byte word at `S_PAIR_ROOM`, as the text stores it. -/
theorem room_halves (S : BitVec 64) (d : BitVec 64) :
    ((S + 3856#64) ↦₆₄ d) = ((S + 3856#64) ↦₃₂ d.extractLsb' 0 32) ∗ ((S + 3860#64) ↦₃₂ d.extractLsb' 32 32) := by
  have e : S + 3856#64 + 4#64 = S + 3860#64 := by rw [BitVec.add_assoc]; rfl
  rw [pointsTo64_halves, e]

theorem room_new (S : BitVec 64) : ((S + 3856#64) ↦₆₄ 4294967296#64) = ((S + 3856#64) ↦₃₂ 0#32) ∗ ((S + 3860#64) ↦₃₂ 1#32) := room_halves S _

/-! ## The full path -/

#kernel_rfl slF_c0_fn (fun (W : BitVec 64) (inl : Nat) => slF 0 7 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(S_ARENA_TOP, nb ARENA_TOP_INIT), (S_ARENA_LIMIT, nb C_ARENA_WORDS), (ConLecheX86.F2.Prove.F0.LayoutJoinM.S_ARENA_LIMIT_APP, nb (C_ARENA_WORDS - 3)), (S_SCR_BASE, nb C_ARENA_WORDS), (S_SCR_MARK, nb C_ARENA_WORDS), (S_PROMO_TOP, nb C_ARENA_WORDS), (S_PROMO_LIMIT, nb C_ARENA_WORDS)])
theorem slF_c0 (W : BitVec 64) (inl : Nat) : slF 0 7 W inl =
    [(S_ARENA_TOP, nb ARENA_TOP_INIT), (S_ARENA_LIMIT, nb C_ARENA_WORDS), (ConLecheX86.F2.Prove.F0.LayoutJoinM.S_ARENA_LIMIT_APP, nb (C_ARENA_WORDS - 3)), (S_SCR_BASE, nb C_ARENA_WORDS), (S_SCR_MARK, nb C_ARENA_WORDS), (S_PROMO_TOP, nb C_ARENA_WORDS), (S_PROMO_LIMIT, nb C_ARENA_WORDS)] := congrFun (congrFun slF_c0_fn W) inl
#kernel_rfl olF_c0_fn (fun (old : Nat → BitVec 64) => olF 0 7 old)
  (fun (old : Nat → BitVec 64) =>
    [(72, old 72), (80, old 80), (88, old 88), (2048, old 2048), (2056, old 2056), (2104, old 2104), (2112, old 2112)])
theorem olF_c0 (old : Nat → BitVec 64) : olF 0 7 old =
    [(72, old 72), (80, old 80), (88, old 88), (2048, old 2048), (2056, old 2056), (2104, old 2104), (2112, old 2112)] := congrFun olF_c0_fn old

#kernel_rfl slF_cA_fn (fun (W : BitVec 64) (inl : Nat) => slF 7 9 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(S_TAPP_BASE, (at' W W_TAPP)), (S_TAPP_MASK, nb ((2 ^ (lgAppM full.toLMap inl) - 1) * 2 ^ EL_LG_HOT)), (S_TAPP_SHIFT, nb (tappLimit (lgAppM full.toLMap inl))), (S_TAPP_LIMIT, nb (tappLimit (lgAppM full.toLMap inl))), (S_TAPP_ROOM, nb (tappLimit (lgAppM full.toLMap inl))), (S_TAPP_MARKR, nb 0),
     (S_TAPP_MASKI, nb (2 ^ lgAppM full.toLMap inl - 1)), (S_TAPP_SHIFTI, nb (EL_SH_HOT - lgAppM full.toLMap inl + EL_LG_HOT)), (S_TAPP_CAP, nb (tappLimit (lgAppM full.toLMap inl)))])
theorem slF_cA (W : BitVec 64) (inl : Nat) : slF 7 9 W inl =
    [(S_TAPP_BASE, (at' W W_TAPP)), (S_TAPP_MASK, nb ((2 ^ (lgAppM full.toLMap inl) - 1) * 2 ^ EL_LG_HOT)), (S_TAPP_SHIFT, nb (tappLimit (lgAppM full.toLMap inl))), (S_TAPP_LIMIT, nb (tappLimit (lgAppM full.toLMap inl))), (S_TAPP_ROOM, nb (tappLimit (lgAppM full.toLMap inl))), (S_TAPP_MARKR, nb 0),
     (S_TAPP_MASKI, nb (2 ^ lgAppM full.toLMap inl - 1)), (S_TAPP_SHIFTI, nb (EL_SH_HOT - lgAppM full.toLMap inl + EL_LG_HOT)), (S_TAPP_CAP, nb (tappLimit (lgAppM full.toLMap inl)))] := congrFun (congrFun slF_cA_fn W) inl
#kernel_rfl olF_cA_fn (fun (old : Nat → BitVec 64) => olF 7 9 old)
  (fun (old : Nat → BitVec 64) =>
    [(128, old 128), (136, old 136), (144, old 144), (160, old 160), (152, old 152), (2064, old 2064), (2304, old 2304), (2312, old 2312), (2320, old 2320)])
theorem olF_cA (old : Nat → BitVec 64) : olF 7 9 old =
    [(128, old 128), (136, old 136), (144, old 144), (160, old 160), (152, old 152), (2064, old 2064), (2304, old 2304), (2312, old 2312), (2320, old 2320)] := congrFun olF_cA_fn old

#kernel_rfl slF_cL_fn (fun (W : BitVec 64) (inl : Nat) => slF 16 8 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(S_TLAM_BASE, (at' W W_TLAM)), (S_TLAM_MASK, nb ((2 ^ (lgLamM full.toLMap inl) - 1) * 2 ^ EL_LG_HOT)), (S_TLAM_MASKI, nb (2 ^ lgLamM full.toLMap inl - 1)), (S_TLAM_CAP, nb (2 ^ lgLamM full.toLMap inl)), (S_TLAM_SHIFT, nb (2 ^ (lgLamM full.toLMap inl))), (S_TLAM_LIMIT, nb (hotLimit (lgLamM full.toLMap inl))), (S_TLAM_ROOM, nb (hotLimit (lgLamM full.toLMap inl))), (S_TLAM_MARKR, nb 0)])
theorem slF_cL (W : BitVec 64) (inl : Nat) : slF 16 8 W inl =
    [(S_TLAM_BASE, (at' W W_TLAM)), (S_TLAM_MASK, nb ((2 ^ (lgLamM full.toLMap inl) - 1) * 2 ^ EL_LG_HOT)), (S_TLAM_MASKI, nb (2 ^ lgLamM full.toLMap inl - 1)), (S_TLAM_CAP, nb (2 ^ lgLamM full.toLMap inl)), (S_TLAM_SHIFT, nb (2 ^ (lgLamM full.toLMap inl))), (S_TLAM_LIMIT, nb (hotLimit (lgLamM full.toLMap inl))), (S_TLAM_ROOM, nb (hotLimit (lgLamM full.toLMap inl))), (S_TLAM_MARKR, nb 0)] := congrFun (congrFun slF_cL_fn W) inl
#kernel_rfl olF_cL_fn (fun (old : Nat → BitVec 64) => olF 16 8 old)
  (fun (old : Nat → BitVec 64) =>
    [(192, old 192), (200, old 200), (2328, old 2328), (2336, old 2336), (208, old 208), (224, old 224), (216, old 216), (2072, old 2072)])
theorem olF_cL (old : Nat → BitVec 64) : olF 16 8 old =
    [(192, old 192), (200, old 200), (2328, old 2328), (2336, old 2336), (208, old 208), (224, old 224), (216, old 216), (2072, old 2072)] := congrFun olF_cL_fn old

#kernel_rfl slF_cI_fn (fun (W : BitVec 64) (inl : Nat) => slF 24 8 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(S_TPI_BASE, (at' W W_TPI)), (S_TPI_MASK, nb ((2 ^ (lgPiM full.toLMap inl) - 1) * 2 ^ EL_LG_HOT)), (S_TPI_MASKI, nb (2 ^ lgPiM full.toLMap inl - 1)), (S_TPI_CAP, nb (2 ^ lgPiM full.toLMap inl)), (S_TPI_SHIFT, nb (2 ^ (lgPiM full.toLMap inl))), (S_TPI_LIMIT, nb (hotLimit (lgPiM full.toLMap inl))), (S_TPI_ROOM, nb (hotLimit (lgPiM full.toLMap inl))), (S_TPI_MARKR, nb 0)])
theorem slF_cI (W : BitVec 64) (inl : Nat) : slF 24 8 W inl =
    [(S_TPI_BASE, (at' W W_TPI)), (S_TPI_MASK, nb ((2 ^ (lgPiM full.toLMap inl) - 1) * 2 ^ EL_LG_HOT)), (S_TPI_MASKI, nb (2 ^ lgPiM full.toLMap inl - 1)), (S_TPI_CAP, nb (2 ^ lgPiM full.toLMap inl)), (S_TPI_SHIFT, nb (2 ^ (lgPiM full.toLMap inl))), (S_TPI_LIMIT, nb (hotLimit (lgPiM full.toLMap inl))), (S_TPI_ROOM, nb (hotLimit (lgPiM full.toLMap inl))), (S_TPI_MARKR, nb 0)] := congrFun (congrFun slF_cI_fn W) inl
#kernel_rfl olF_cI_fn (fun (old : Nat → BitVec 64) => olF 24 8 old)
  (fun (old : Nat → BitVec 64) =>
    [(256, old 256), (264, old 264), (2344, old 2344), (2352, old 2352), (272, old 272), (288, old 288), (280, old 280), (2080, old 2080)])
theorem olF_cI (old : Nat → BitVec 64) : olF 24 8 old =
    [(256, old 256), (264, old 264), (2344, old 2344), (2352, old 2352), (272, old 272), (288, old 288), (280, old 280), (2080, old 2080)] := congrFun olF_cI_fn old

#kernel_rfl slF_cG_fn (fun (W : BitVec 64) (inl : Nat) => slF 32 6 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(S_TGEN_BASE, (at' W W_TGEN)), (S_TGEN_MASK, nb ((2 ^ (lgGenM full.toLMap inl) - 1) * 2 ^ EL_LG_GEN)), (S_TGEN_SHIFT, nb (EL_SH_GEN - (lgGenM full.toLMap inl))), (S_TGEN_LIMIT, nb (hotLimit (lgGenM full.toLMap inl))), (S_TGEN_MARK, nb (hotLimit (lgGenM full.toLMap inl))), (ConLecheX86.Hand.Prove.F0.FirstHomes.S_TGEN_FSHIFT, nb (EL_SH_GEN - (lgGenM full.toLMap inl)))])
theorem slF_cG (W : BitVec 64) (inl : Nat) : slF 32 6 W inl =
    [(S_TGEN_BASE, (at' W W_TGEN)), (S_TGEN_MASK, nb ((2 ^ (lgGenM full.toLMap inl) - 1) * 2 ^ EL_LG_GEN)), (S_TGEN_SHIFT, nb (EL_SH_GEN - (lgGenM full.toLMap inl))), (S_TGEN_LIMIT, nb (hotLimit (lgGenM full.toLMap inl))), (S_TGEN_MARK, nb (hotLimit (lgGenM full.toLMap inl))), (ConLecheX86.Hand.Prove.F0.FirstHomes.S_TGEN_FSHIFT, nb (EL_SH_GEN - (lgGenM full.toLMap inl)))] := congrFun (congrFun slF_cG_fn W) inl
#kernel_rfl olF_cG_fn (fun (old : Nat → BitVec 64) => olF 32 6 old)
  (fun (old : Nat → BitVec 64) =>
    [(320, old 320), (328, old 328), (336, old 336), (352, old 352), (2088, old 2088), (3704, old 3704)])
theorem olF_cG (old : Nat → BitVec 64) : olF 32 6 old =
    [(320, old 320), (328, old 328), (336, old 336), (352, old 352), (2088, old 2088), (3704, old 3704)] := congrFun olF_cG_fn old

#kernel_rfl slF_cX_fn (fun (W : BitVec 64) (inl : Nat) => slF 38 4 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(S_XMAP_BASE, at' W W_XMAP), (S_XMAP_MASK, nb ((2 ^ lgXM full inl - 1) * 2 ^ EL_LG_GEN)), (S_XMAP_SHIFT, nb (EL_SH_GEN - lgXM full inl)), (S_XMAP_LIMIT, nb (2 ^ lgXM full inl / 2))])
theorem slF_cX (W : BitVec 64) (inl : Nat) : slF 38 4 W inl =
    [(S_XMAP_BASE, at' W W_XMAP), (S_XMAP_MASK, nb ((2 ^ lgXM full inl - 1) * 2 ^ EL_LG_GEN)), (S_XMAP_SHIFT, nb (EL_SH_GEN - lgXM full inl)), (S_XMAP_LIMIT, nb (2 ^ lgXM full inl / 2))] := congrFun (congrFun slF_cX_fn W) inl
#kernel_rfl olF_cX_fn (fun (old : Nat → BitVec 64) => olF 38 4 old)
  (fun (old : Nat → BitVec 64) =>
    [(880, old 880), (560, old 560), (568, old 568), (584, old 584)])
theorem olF_cX (old : Nat → BitVec 64) : olF 38 4 old =
    [(880, old 880), (560, old 560), (568, old 568), (584, old 584)] := congrFun olF_cX_fn old

#kernel_rfl slF_cT2_fn (fun (W : BitVec 64) (inl : Nat) => slF 42 4 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(S_T2M_BASE, at' W W_T2M), (S_T2M_MASK, nb ((2 ^ lgT2M full inl - 1) * 2 ^ EL_LG_GEN)), (S_T2M_SHIFT, nb (EL_SH_GEN - lgT2M full inl)), (S_T2M_LIMIT, nb (hotLimit (lgT2M full inl)))])
theorem slF_cT2 (W : BitVec 64) (inl : Nat) : slF 42 4 W inl =
    [(S_T2M_BASE, at' W W_T2M), (S_T2M_MASK, nb ((2 ^ lgT2M full inl - 1) * 2 ^ EL_LG_GEN)), (S_T2M_SHIFT, nb (EL_SH_GEN - lgT2M full inl)), (S_T2M_LIMIT, nb (hotLimit (lgT2M full inl)))] := congrFun (congrFun slF_cT2_fn W) inl
#kernel_rfl olF_cT2_fn (fun (old : Nat → BitVec 64) => olF 42 4 old)
  (fun (old : Nat → BitVec 64) =>
    [(1496, old 1496), (1504, old 1504), (1512, old 1512), (1528, old 1528)])
theorem olF_cT2 (old : Nat → BitVec 64) : olF 42 4 old =
    [(1496, old 1496), (1504, old 1504), (1512, old 1512), (1528, old 1528)] := congrFun olF_cT2_fn old

#kernel_rfl slF_cT1_fn (fun (W : BitVec 64) (inl : Nat) => slF 46 6 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(S_T1M_BASE, at' W W_T1M), (S_T1M_MASK, nb ((2 ^ lgT1M full inl - 1) * 2 ^ EL_LG_GEN)), (S_T1M_SHIFT, nb (EL_SH_GEN - lgT1M full inl)), (S_T1M_LIMIT, nb (hotLimit (lgT1M full inl))),
     (ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_BASE, at' W ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL),
     (ConLecheX86.Hand.Prove.F0.AskLayout.S_ASK_BASE, at' W ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_FULL)])
theorem slF_cT1 (W : BitVec 64) (inl : Nat) : slF 46 6 W inl =
    [(S_T1M_BASE, at' W W_T1M), (S_T1M_MASK, nb ((2 ^ lgT1M full inl - 1) * 2 ^ EL_LG_GEN)), (S_T1M_SHIFT, nb (EL_SH_GEN - lgT1M full inl)), (S_T1M_LIMIT, nb (hotLimit (lgT1M full inl))),
     (ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_BASE, at' W ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL),
     (ConLecheX86.Hand.Prove.F0.AskLayout.S_ASK_BASE, at' W ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_FULL)] := congrFun (congrFun slF_cT1_fn W) inl
#kernel_rfl olF_cT1_fn (fun (old : Nat → BitVec 64) => olF 46 6 old)
  (fun (old : Nat → BitVec 64) =>
    [(1536, old 1536), (1544, old 1544), (1552, old 1552), (1568, old 1568), (1576, old 1576), (3688, old 3688)])
theorem olF_cT1 (old : Nat → BitVec 64) : olF 46 6 old =
    [(1536, old 1536), (1544, old 1544), (1552, old 1552), (1568, old 1568), (1576, old 1576), (3688, old 3688)] := congrFun olF_cT1_fn old

#kernel_rfl slF_cR_fn (fun (W : BitVec 64) (inl : Nat) => slF 52 5 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR2_BASE, at' W ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_FULL), (ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR_ROOM, roomNumW), (S_PAIR_BASE, at' W W_PAIR), (S_PAIR_MASK, nb ((2 ^ lgPairM full inl - 1) * 2 ^ EL_LG_PAIR)), (S_PAIR_SHIFT, nb (EL_SH_PAIR - lgPairM full inl))])
theorem slF_cR (W : BitVec 64) (inl : Nat) : slF 52 5 W inl =
    [(ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR2_BASE, at' W ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_FULL), (ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR_ROOM, roomNumW), (S_PAIR_BASE, at' W W_PAIR), (S_PAIR_MASK, nb ((2 ^ lgPairM full inl - 1) * 2 ^ EL_LG_PAIR)), (S_PAIR_SHIFT, nb (EL_SH_PAIR - lgPairM full inl))] := congrFun (congrFun slF_cR_fn W) inl
#kernel_rfl olF_cR_fn (fun (old : Nat → BitVec 64) => olF 52 5 old)
  (fun (old : Nat → BitVec 64) =>
    [(3864, old 3864), (3856, old 3856), (896, old 896), (592, old 592), (600, old 600)])
theorem olF_cR (old : Nat → BitVec 64) : olF 52 5 old =
    [(3864, old 3864), (3856, old 3856), (896, old 896), (592, old 592), (600, old 600)] := congrFun olF_cR_fn old

#kernel_rfl slF_cM_fn (fun (W : BitVec 64) (inl : Nat) => slF 57 4 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(S_LOCAL_BASE, at' W W_LOCAL), (S_LOCAL_MASK, nb ((2 ^ lgLocal inl - 1) * 2 ^ 5)), (S_LOCAL_SHIFT, nb (59 - lgLocal inl)), (S_LBV_BASE, at' W W_LBV)])
theorem slF_cM (W : BitVec 64) (inl : Nat) : slF 57 4 W inl =
    [(S_LOCAL_BASE, at' W W_LOCAL), (S_LOCAL_MASK, nb ((2 ^ lgLocal inl - 1) * 2 ^ 5)), (S_LOCAL_SHIFT, nb (59 - lgLocal inl)), (S_LBV_BASE, at' W W_LBV)] := congrFun (congrFun slF_cM_fn W) inl
#kernel_rfl olF_cM_fn (fun (old : Nat → BitVec 64) => olF 57 4 old)
  (fun (old : Nat → BitVec 64) =>
    [(1480, old 1480), (656, old 656), (664, old 664), (1488, old 1488)])
theorem olF_cM (old : Nat → BitVec 64) : olF 57 4 old =
    [(1480, old 1480), (656, old 656), (664, old 664), (1488, old 1488)] := congrFun olF_cM_fn old

#kernel_rfl slF_cS_fn (fun (W : BitVec 64) (inl : Nat) => slF 61 15 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(S_RULET_MASK, nb ((2 ^ lgSideM full.toLMap inl - 1) * 2 ^ EL_LG_SIDE)), (S_RULET_SHIFT, nb (EL_SH_SIDE - lgSideM full.toLMap inl)), (S_LEQV_MASK, nb ((2 ^ lgSideM full.toLMap inl - 1) * 2 ^ EL_LG_SIDE)), (S_LEQV_SHIFT, nb (EL_SH_SIDE - lgSideM full.toLMap inl)), (S_INST_MASK, nb ((2 ^ lgInstM full inl - 1) * 2 ^ EL_LG_SIDE)), (S_INST_SHIFT, nb (EL_SH_SIDE - lgInstM full inl)),
     (S_IM_MASK, nb (2 ^ lgInstM full inl * 8 - 32)), (S_IM_MASK2, nb (2 ^ lgInstM full inl * 8 - 64)),
     (S_IM_IDX2, nb (2 ^ lgInstM full inl * 8 - 64) >>> 6), (S_IM_IDX, nb (2 ^ lgInstM full inl * 8 - 32) >>> 5),
     (S_RULET_BASE, at' W W_RULET), (S_LEQV_BASE, at' W W_LEQV), (S_INST_BASE, at' W W_INST), (S_IM_BASE2, at' W W_INST + nb (2 ^ lgInstM full inl * 8)),
     (S_LX_BASE, at' W W_LX)])
theorem slF_cS (W : BitVec 64) (inl : Nat) : slF 61 15 W inl =
    [(S_RULET_MASK, nb ((2 ^ lgSideM full.toLMap inl - 1) * 2 ^ EL_LG_SIDE)), (S_RULET_SHIFT, nb (EL_SH_SIDE - lgSideM full.toLMap inl)), (S_LEQV_MASK, nb ((2 ^ lgSideM full.toLMap inl - 1) * 2 ^ EL_LG_SIDE)), (S_LEQV_SHIFT, nb (EL_SH_SIDE - lgSideM full.toLMap inl)), (S_INST_MASK, nb ((2 ^ lgInstM full inl - 1) * 2 ^ EL_LG_SIDE)), (S_INST_SHIFT, nb (EL_SH_SIDE - lgInstM full inl)),
     (S_IM_MASK, nb (2 ^ lgInstM full inl * 8 - 32)), (S_IM_MASK2, nb (2 ^ lgInstM full inl * 8 - 64)),
     (S_IM_IDX2, nb (2 ^ lgInstM full inl * 8 - 64) >>> 6), (S_IM_IDX, nb (2 ^ lgInstM full inl * 8 - 32) >>> 5),
     (S_RULET_BASE, at' W W_RULET), (S_LEQV_BASE, at' W W_LEQV), (S_INST_BASE, at' W W_INST), (S_IM_BASE2, at' W W_INST + nb (2 ^ lgInstM full inl * 8)),
     (S_LX_BASE, at' W W_LX)] := congrFun (congrFun slF_cS_fn W) inl
#kernel_rfl olF_cS_fn (fun (old : Nat → BitVec 64) => olF 61 15 old)
  (fun (old : Nat → BitVec 64) =>
    [(608, old 608), (616, old 616), (624, old 624), (632, old 632), (640, old 640), (648, old 648), (3592, old 3592), (3600, old 3600), (3624, old 3624), (3616, old 3616), (904, old 904), (912, old 912), (920, old 920), (3608, old 3608),
     (3632, old 3632)])
theorem olF_cS (old : Nat → BitVec 64) : olF 61 15 old =
    [(608, old 608), (616, old 616), (624, old 624), (632, old 632), (640, old 640), (648, old 648), (3592, old 3592), (3600, old 3600), (3624, old 3624), (3616, old 3616), (904, old 904), (912, old 912), (920, old 920), (3608, old 3608),
     (3632, old 3632)] := congrFun olF_cS_fn old

#kernel_rfl slF_cZ1_fn (fun (W : BitVec 64) (inl : Nat) => slF 76 13 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(S_XREC_BASE, at' W W_XREC), (S_XREC_TOP, nb 1), (S_WALK_BASE, at' W W_WALK), (S_BVAR_BASE, at' W W_BVAR), (S_OVLREC_TOP, at' W W_OVLREC), (S_OVLREC_BASE, at' W W_OVLREC), (S_OVL_BASE, at' W W_OVL), (S_OVLMAP_BASE, at' W W_OVLMAP), (S_LIMB_BASE, at' W W_LIMB), (S_LIMB_TOP, at' W W_LIMB), (S_LIMB_CAP, nb (C_LIMB / 2 ^ EL_WORD_SHIFT)), (S_XSTK_TOP, at' W W_XSTK), (S_XSTK_LIMIT, at' W (W_XSTK + C_XSTK))])
theorem slF_cZ1 (W : BitVec 64) (inl : Nat) : slF 76 13 W inl =
    [(S_XREC_BASE, at' W W_XREC), (S_XREC_TOP, nb 1), (S_WALK_BASE, at' W W_WALK), (S_BVAR_BASE, at' W W_BVAR), (S_OVLREC_TOP, at' W W_OVLREC), (S_OVLREC_BASE, at' W W_OVLREC), (S_OVL_BASE, at' W W_OVL), (S_OVLMAP_BASE, at' W W_OVLMAP), (S_LIMB_BASE, at' W W_LIMB), (S_LIMB_TOP, at' W W_LIMB), (S_LIMB_CAP, nb (C_LIMB / 2 ^ EL_WORD_SHIFT)), (S_XSTK_TOP, at' W W_XSTK), (S_XSTK_LIMIT, at' W (W_XSTK + C_XSTK))] := congrFun (congrFun slF_cZ1_fn W) inl
#kernel_rfl olF_cZ1_fn (fun (old : Nat → BitVec 64) => olF 76 13 old)
  (fun (old : Nat → BitVec 64) =>
    [(888, old 888), (552, old 552), (928, old 928), (384, old 384), (544, old 544), (1392, old 1392), (1400, old 1400), (1448, old 1448), (712, old 712), (672, old 672), (720, old 720), (680, old 680), (688, old 688)])
theorem olF_cZ1 (old : Nat → BitVec 64) : olF 76 13 old =
    [(888, old 888), (552, old 552), (928, old 928), (384, old 384), (544, old 544), (1392, old 1392), (1400, old 1400), (1448, old 1448), (712, old 712), (672, old 672), (720, old 720), (680, old 680), (688, old 688)] := congrFun olF_cZ1_fn old

#kernel_rfl slF_cZ2_fn (fun (W : BitVec 64) (inl : Nat) => slF 89 15 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(S_TAIL_BASE, at' W W_TAIL), (S_TAIL_LIMIT, at' W (W_TAIL + C_PBUF)), (S_LIST_BASE, at' W W_LISTBUF), (S_LIST_TOP, at' W W_LISTBUF), (S_LIST_LIMIT, at' W (W_LISTBUF + C_PBUF)), (S_IND_BASE, at' W W_INDBUF), (S_IND_TOP, at' W W_INDBUF), (S_IND_LIMIT, at' W (W_INDBUF + C_PBUF)), (S_RULE_BASE, at' W W_RULEBUF), (S_RULE_TOP, at' W W_RULEBUF), (S_RULE_LIMIT, at' W (W_RULEBUF + C_PBUF)), (S_ORD_BASE, at' W W_ORD), (S_ORD_LIMIT, at' W (W_ORD + C_ORD)), (S_STRBUF_BASE, at' W W_STRBUF), (S_STRBUF_LIMIT, at' W (W_STRBUF + C_STRBUF))])
theorem slF_cZ2 (W : BitVec 64) (inl : Nat) : slF 89 15 W inl =
    [(S_TAIL_BASE, at' W W_TAIL), (S_TAIL_LIMIT, at' W (W_TAIL + C_PBUF)), (S_LIST_BASE, at' W W_LISTBUF), (S_LIST_TOP, at' W W_LISTBUF), (S_LIST_LIMIT, at' W (W_LISTBUF + C_PBUF)), (S_IND_BASE, at' W W_INDBUF), (S_IND_TOP, at' W W_INDBUF), (S_IND_LIMIT, at' W (W_INDBUF + C_PBUF)), (S_RULE_BASE, at' W W_RULEBUF), (S_RULE_TOP, at' W W_RULEBUF), (S_RULE_LIMIT, at' W (W_RULEBUF + C_PBUF)), (S_ORD_BASE, at' W W_ORD), (S_ORD_LIMIT, at' W (W_ORD + C_ORD)), (S_STRBUF_BASE, at' W W_STRBUF), (S_STRBUF_LIMIT, at' W (W_STRBUF + C_STRBUF))] := congrFun (congrFun slF_cZ2_fn W) inl
#kernel_rfl olF_cZ2_fn (fun (old : Nat → BitVec 64) => olF 89 15 old)
  (fun (old : Nat → BitVec 64) =>
    [(744, old 744), (1224, old 1224), (752, old 752), (760, old 760), (768, old 768), (776, old 776), (784, old 784), (792, old 792), (800, old 800), (808, old 808), (816, old 816), (824, old 824), (832, old 832), (1616, old 1616), (1232, old 1232)])
theorem olF_cZ2 (old : Nat → BitVec 64) : olF 89 15 old =
    [(744, old 744), (1224, old 1224), (752, old 752), (760, old 760), (768, old 768), (776, old 776), (784, old 784), (792, old 792), (800, old 800), (808, old 808), (816, old 816), (824, old 824), (832, old 832), (1616, old 1616), (1232, old 1232)] := congrFun olF_cZ2_fn old

#kernel_rfl slF_cZ3_fn (fun (W : BitVec 64) (inl : Nat) => slF 104 20 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(S_IB_BASE, at' W W_IB), (S_IB_TOP, at' W W_IB), (S_IB_LIMIT, at' W (W_IB + C_IB)), (S_NMAP_BASE, at' W W_NMAP), (S_LMAP_BASE, at' W W_LMAP), (S_EMAP_BASE, at' W W_EMAP), (S_IDMAP_CAP, nb C_IDMAP), (S_DECL_BASE, at' W W_DECL), (S_DECL_CAP, nb C_DECL), (S_BLOCK_BASE, at' W W_BLOCK), (S_BLOCK_CAP, nb C_BLOCK), (S_ORDER_BASE, at' W W_ORDER), (S_HOISTIX_BASE, at' W W_HOISTIX), (S_PN_BASE, at' W W_PN), (S_ENV_BASE, at' W W_ENV), (S_ENV_LIMIT, at' W (W_ENV + C_ENV)), (S_ENV_TOP, at' W (W_ENV + EL_ENV_FIRST)), (S_ENV_SCAN, at' W (W_ENV + EL_ENV_FIRST)), (S_STACK_TOP, at' W W_STACK_HI), (S_STACK_LIMIT, at' W (W_STACK_LO + C_STACK_SLACK))])
theorem slF_cZ3 (W : BitVec 64) (inl : Nat) : slF 104 20 W inl =
    [(S_IB_BASE, at' W W_IB), (S_IB_TOP, at' W W_IB), (S_IB_LIMIT, at' W (W_IB + C_IB)), (S_NMAP_BASE, at' W W_NMAP), (S_LMAP_BASE, at' W W_LMAP), (S_EMAP_BASE, at' W W_EMAP), (S_IDMAP_CAP, nb C_IDMAP), (S_DECL_BASE, at' W W_DECL), (S_DECL_CAP, nb C_DECL), (S_BLOCK_BASE, at' W W_BLOCK), (S_BLOCK_CAP, nb C_BLOCK), (S_ORDER_BASE, at' W W_ORDER), (S_HOISTIX_BASE, at' W W_HOISTIX), (S_PN_BASE, at' W W_PN), (S_ENV_BASE, at' W W_ENV), (S_ENV_LIMIT, at' W (W_ENV + C_ENV)), (S_ENV_TOP, at' W (W_ENV + EL_ENV_FIRST)), (S_ENV_SCAN, at' W (W_ENV + EL_ENV_FIRST)), (S_STACK_TOP, at' W W_STACK_HI), (S_STACK_LIMIT, at' W (W_STACK_LO + C_STACK_SLACK))] := congrFun (congrFun slF_cZ3_fn W) inl
#kernel_rfl olF_cZ3_fn (fun (old : Nat → BitVec 64) => olF 104 20 old)
  (fun (old : Nat → BitVec 64) =>
    [(936, old 936), (944, old 944), (952, old 952), (1024, old 1024), (1032, old 1032), (1040, old 1040), (1072, old 1072), (1080, old 1080), (1096, old 1096), (1112, old 1112), (1128, old 1128), (1192, old 1192), (1608, old 1608), (840, old 840), (1248, old 1248), (1264, old 1264), (1256, old 1256), (1272, old 1272), (1216, old 1216), (56, old 56)])
theorem olF_cZ3 (old : Nat → BitVec 64) : olF 104 20 old =
    [(936, old 936), (944, old 944), (952, old 952), (1024, old 1024), (1032, old 1032), (1040, old 1040), (1072, old 1072), (1080, old 1080), (1096, old 1096), (1112, old 1112), (1128, old 1128), (1192, old 1192), (1608, old 1608), (840, old 840), (1248, old 1248), (1264, old 1264), (1256, old 1256), (1272, old 1272), (1216, old 1216), (56, old 56)] := congrFun olF_cZ3_fn old

#kernel_rfl slF_cN_fn (fun (W : BitVec 64) (inl : Nat) => slF 124 8 W inl)
  (fun (W : BitVec 64) (inl : Nat) =>
    [(S_ARENA_B, at' W W_ARENA), (S_ARENA_END, nb C_ARENA_WORDS), (S_XREC_LIMIT, nb C_XREC), (S_HOISTIX_BYTES, nb C_HOISTIX), (S_PBUF_BYTES, nb C_PBUF), (S_STRBUF_BYTES, nb C_STRBUF), (S_XMLIM, nb 0), (S_SMALL, nb 0)])
theorem slF_cN (W : BitVec 64) (inl : Nat) : slF 124 8 W inl =
    [(S_ARENA_B, at' W W_ARENA), (S_ARENA_END, nb C_ARENA_WORDS), (S_XREC_LIMIT, nb C_XREC), (S_HOISTIX_BYTES, nb C_HOISTIX), (S_PBUF_BYTES, nb C_PBUF), (S_STRBUF_BYTES, nb C_STRBUF), (S_XMLIM, nb 0), (S_SMALL, nb 0)] := congrFun (congrFun slF_cN_fn W) inl
#kernel_rfl olF_cN_fn (fun (old : Nat → BitVec 64) => olF 124 8 old)
  (fun (old : Nat → BitVec 64) =>
    [(2144, old 2144), (2192, old 2192), (2152, old 2152), (2160, old 2160), (2168, old 2168), (2176, old 2176), (4048, old 4048), (2184, old 2184)])
theorem olF_cN (old : Nat → BitVec 64) : olF 124 8 old =
    [(2144, old 2144), (2192, old 2192), (2152, old 2152), (2160, old 2160), (2168, old 2168), (2176, old 2176), (4048, old 4048), (2184, old 2184)] := congrFun olF_cN_fn old

/-! ## The small path -/

#kernel_rfl slS_sB_fn (fun (W : BitVec 64) (inl L : Nat) => slS 0 10 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(S_ARENA_END, nb (smArenaWords L)), (S_ARENA_B, at' W W_ARENA_SM), (S_IDMAP_CAP, nb (smIdmap L)), (S_HOISTIX_BYTES, nb C_HOISTIX_SM), (S_ARENA_LIMIT, nb (smArenaLimit L)), (ConLecheX86.F2.Prove.F0.LayoutJoinM.S_ARENA_LIMIT_APP, nb (smArenaLimit L - 3)), (S_NMAP_BASE, at' W (W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit L)), (S_LMAP_BASE, at' W (W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit L + 4 * smIdmap L)), (S_EMAP_BASE, at' W (W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit L + 8 * smIdmap L)), (S_HOISTIX_BASE, at' W (W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit L + 12 * smIdmap L))])
theorem slS_sB (W : BitVec 64) (inl L : Nat) : slS 0 10 W inl L =
    [(S_ARENA_END, nb (smArenaWords L)), (S_ARENA_B, at' W W_ARENA_SM), (S_IDMAP_CAP, nb (smIdmap L)), (S_HOISTIX_BYTES, nb C_HOISTIX_SM), (S_ARENA_LIMIT, nb (smArenaLimit L)), (ConLecheX86.F2.Prove.F0.LayoutJoinM.S_ARENA_LIMIT_APP, nb (smArenaLimit L - 3)), (S_NMAP_BASE, at' W (W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit L)), (S_LMAP_BASE, at' W (W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit L + 4 * smIdmap L)), (S_EMAP_BASE, at' W (W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit L + 8 * smIdmap L)), (S_HOISTIX_BASE, at' W (W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit L + 12 * smIdmap L))] := congrFun (congrFun (congrFun slS_sB_fn W) inl) L
#kernel_rfl olS_sB_fn (fun (old : Nat → BitVec 64) => olS 0 10 old)
  (fun (old : Nat → BitVec 64) =>
    [(2192, old 2192), (2144, old 2144), (1072, old 1072), (2160, old 2160), (80, old 80), (88, old 88), (1024, old 1024), (1032, old 1032), (1040, old 1040), (1608, old 1608)])
theorem olS_sB (old : Nat → BitVec 64) : olS 0 10 old =
    [(2192, old 2192), (2144, old 2144), (1072, old 1072), (2160, old 2160), (80, old 80), (88, old 88), (1024, old 1024), (1032, old 1032), (1040, old 1040), (1608, old 1608)] := congrFun olS_sB_fn old

#kernel_rfl slS_s0_fn (fun (W : BitVec 64) (inl L : Nat) => slS 10 6 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(S_ARENA_TOP, nb ARENA_TOP_INIT), (S_SCR_BASE, nb C_ARENA_WORDS), (S_SCR_MARK, nb C_ARENA_WORDS), (S_PROMO_TOP, nb C_ARENA_WORDS), (S_PROMO_LIMIT, nb C_ARENA_WORDS), (S_SMALL, nb 1)])
theorem slS_s0 (W : BitVec 64) (inl L : Nat) : slS 10 6 W inl L =
    [(S_ARENA_TOP, nb ARENA_TOP_INIT), (S_SCR_BASE, nb C_ARENA_WORDS), (S_SCR_MARK, nb C_ARENA_WORDS), (S_PROMO_TOP, nb C_ARENA_WORDS), (S_PROMO_LIMIT, nb C_ARENA_WORDS), (S_SMALL, nb 1)] := congrFun (congrFun (congrFun slS_s0_fn W) inl) L
#kernel_rfl olS_s0_fn (fun (old : Nat → BitVec 64) => olS 10 6 old)
  (fun (old : Nat → BitVec 64) =>
    [(72, old 72), (2048, old 2048), (2056, old 2056), (2104, old 2104), (2112, old 2112), (2184, old 2184)])
theorem olS_s0 (old : Nat → BitVec 64) : olS 10 6 old =
    [(72, old 72), (2048, old 2048), (2056, old 2056), (2104, old 2104), (2112, old 2112), (2184, old 2184)] := congrFun olS_s0_fn old

#kernel_rfl slS_sA_fn (fun (W : BitVec 64) (inl L : Nat) => slS 16 9 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(S_TAPP_BASE, (at' W W_TAPP_SM)), (S_TAPP_MASK, nb ((2 ^ (lgAppM (small L).toLMap inl) - 1) * 2 ^ EL_LG_HOT)), (S_TAPP_SHIFT, nb (ConLecheX86.Hand.Prove.F0.FirstHomes.nearR (xOf inl) 5 4194304 (tappLimit (lgAppM (small L).toLMap inl)))), (S_TAPP_LIMIT, nb (tappLimit (lgAppM (small L).toLMap inl))), (S_TAPP_ROOM, nb (tappLimit (lgAppM (small L).toLMap inl))), (S_TAPP_MARKR, nb (tappLimit (lgAppM (small L).toLMap inl) - (hotLimit (lgAppM (small L).toLMap inl) - hotLimit (lgAppM (small L).toLMap inl) / 4))),
     (S_TAPP_MASKI, nb (2 ^ lgAppM (small L).toLMap inl - 1)), (S_TAPP_SHIFTI, nb (EL_SH_HOT - lgAppM (small L).toLMap inl + EL_LG_HOT)), (S_TAPP_CAP, nb (tappLimit (lgAppM (small L).toLMap inl)))])
theorem slS_sA (W : BitVec 64) (inl L : Nat) : slS 16 9 W inl L =
    [(S_TAPP_BASE, (at' W W_TAPP_SM)), (S_TAPP_MASK, nb ((2 ^ (lgAppM (small L).toLMap inl) - 1) * 2 ^ EL_LG_HOT)), (S_TAPP_SHIFT, nb (ConLecheX86.Hand.Prove.F0.FirstHomes.nearR (xOf inl) 5 4194304 (tappLimit (lgAppM (small L).toLMap inl)))), (S_TAPP_LIMIT, nb (tappLimit (lgAppM (small L).toLMap inl))), (S_TAPP_ROOM, nb (tappLimit (lgAppM (small L).toLMap inl))), (S_TAPP_MARKR, nb (tappLimit (lgAppM (small L).toLMap inl) - (hotLimit (lgAppM (small L).toLMap inl) - hotLimit (lgAppM (small L).toLMap inl) / 4))),
     (S_TAPP_MASKI, nb (2 ^ lgAppM (small L).toLMap inl - 1)), (S_TAPP_SHIFTI, nb (EL_SH_HOT - lgAppM (small L).toLMap inl + EL_LG_HOT)), (S_TAPP_CAP, nb (tappLimit (lgAppM (small L).toLMap inl)))] := congrFun (congrFun (congrFun slS_sA_fn W) inl) L
#kernel_rfl olS_sA_fn (fun (old : Nat → BitVec 64) => olS 16 9 old)
  (fun (old : Nat → BitVec 64) =>
    [(128, old 128), (136, old 136), (144, old 144), (160, old 160), (152, old 152), (2064, old 2064), (2304, old 2304), (2312, old 2312), (2320, old 2320)])
theorem olS_sA (old : Nat → BitVec 64) : olS 16 9 old =
    [(128, old 128), (136, old 136), (144, old 144), (160, old 160), (152, old 152), (2064, old 2064), (2304, old 2304), (2312, old 2312), (2320, old 2320)] := congrFun olS_sA_fn old

#kernel_rfl slS_sL_fn (fun (W : BitVec 64) (inl L : Nat) => slS 25 8 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(S_TLAM_BASE, (at' W W_TLAM_SM)), (S_TLAM_MASK, nb ((2 ^ (lgLamM (small L).toLMap inl) - 1) * 2 ^ EL_LG_HOT)), (S_TLAM_MARKR, nb (hotLimit (lgLamM (small L).toLMap inl) / 4)), (S_TLAM_MASKI, nb (2 ^ lgLamM (small L).toLMap inl - 1)), (S_TLAM_CAP, nb (2 ^ lgLamM (small L).toLMap inl)), (S_TLAM_SHIFT, nb (ConLecheX86.Hand.Prove.F0.FirstHomes.clampR (xOf inl) 8 22 (2 ^ (lgLamM (small L).toLMap inl)))), (S_TLAM_LIMIT, nb (hotLimit (lgLamM (small L).toLMap inl))), (S_TLAM_ROOM, nb (hotLimit (lgLamM (small L).toLMap inl)))])
theorem slS_sL (W : BitVec 64) (inl L : Nat) : slS 25 8 W inl L =
    [(S_TLAM_BASE, (at' W W_TLAM_SM)), (S_TLAM_MASK, nb ((2 ^ (lgLamM (small L).toLMap inl) - 1) * 2 ^ EL_LG_HOT)), (S_TLAM_MARKR, nb (hotLimit (lgLamM (small L).toLMap inl) / 4)), (S_TLAM_MASKI, nb (2 ^ lgLamM (small L).toLMap inl - 1)), (S_TLAM_CAP, nb (2 ^ lgLamM (small L).toLMap inl)), (S_TLAM_SHIFT, nb (ConLecheX86.Hand.Prove.F0.FirstHomes.clampR (xOf inl) 8 22 (2 ^ (lgLamM (small L).toLMap inl)))), (S_TLAM_LIMIT, nb (hotLimit (lgLamM (small L).toLMap inl))), (S_TLAM_ROOM, nb (hotLimit (lgLamM (small L).toLMap inl)))] := congrFun (congrFun (congrFun slS_sL_fn W) inl) L
#kernel_rfl olS_sL_fn (fun (old : Nat → BitVec 64) => olS 25 8 old)
  (fun (old : Nat → BitVec 64) =>
    [(192, old 192), (200, old 200), (2072, old 2072), (2328, old 2328), (2336, old 2336), (208, old 208), (224, old 224), (216, old 216)])
theorem olS_sL (old : Nat → BitVec 64) : olS 25 8 old =
    [(192, old 192), (200, old 200), (2072, old 2072), (2328, old 2328), (2336, old 2336), (208, old 208), (224, old 224), (216, old 216)] := congrFun olS_sL_fn old

#kernel_rfl slS_sI_fn (fun (W : BitVec 64) (inl L : Nat) => slS 33 8 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(S_TPI_BASE, (at' W W_TPI_SM)), (S_TPI_MASK, nb ((2 ^ (lgPiM (small L).toLMap inl) - 1) * 2 ^ EL_LG_HOT)), (S_TPI_MARKR, nb (hotLimit (lgPiM (small L).toLMap inl) / 4)), (S_TPI_MASKI, nb (2 ^ lgPiM (small L).toLMap inl - 1)), (S_TPI_CAP, nb (2 ^ lgPiM (small L).toLMap inl)), (S_TPI_SHIFT, nb (ConLecheX86.Hand.Prove.F0.FirstHomes.clampR (xOf inl) 8 19 (2 ^ (lgPiM (small L).toLMap inl)))), (S_TPI_LIMIT, nb (hotLimit (lgPiM (small L).toLMap inl))), (S_TPI_ROOM, nb (hotLimit (lgPiM (small L).toLMap inl)))])
theorem slS_sI (W : BitVec 64) (inl L : Nat) : slS 33 8 W inl L =
    [(S_TPI_BASE, (at' W W_TPI_SM)), (S_TPI_MASK, nb ((2 ^ (lgPiM (small L).toLMap inl) - 1) * 2 ^ EL_LG_HOT)), (S_TPI_MARKR, nb (hotLimit (lgPiM (small L).toLMap inl) / 4)), (S_TPI_MASKI, nb (2 ^ lgPiM (small L).toLMap inl - 1)), (S_TPI_CAP, nb (2 ^ lgPiM (small L).toLMap inl)), (S_TPI_SHIFT, nb (ConLecheX86.Hand.Prove.F0.FirstHomes.clampR (xOf inl) 8 19 (2 ^ (lgPiM (small L).toLMap inl)))), (S_TPI_LIMIT, nb (hotLimit (lgPiM (small L).toLMap inl))), (S_TPI_ROOM, nb (hotLimit (lgPiM (small L).toLMap inl)))] := congrFun (congrFun (congrFun slS_sI_fn W) inl) L
#kernel_rfl olS_sI_fn (fun (old : Nat → BitVec 64) => olS 33 8 old)
  (fun (old : Nat → BitVec 64) =>
    [(256, old 256), (264, old 264), (2080, old 2080), (2344, old 2344), (2352, old 2352), (272, old 272), (288, old 288), (280, old 280)])
theorem olS_sI (old : Nat → BitVec 64) : olS 33 8 old =
    [(256, old 256), (264, old 264), (2080, old 2080), (2344, old 2344), (2352, old 2352), (272, old 272), (288, old 288), (280, old 280)] := congrFun olS_sI_fn old

#kernel_rfl slS_sG_fn (fun (W : BitVec 64) (inl L : Nat) => slS 41 6 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(S_TGEN_BASE, (at' W W_TGEN_SM)), (S_TGEN_MASK, nb ((2 ^ (lgGenM (small L).toLMap inl) - 1) * 2 ^ EL_LG_GEN)), (S_TGEN_SHIFT, nb (EL_SH_GEN - (lgGenM (small L).toLMap inl))), (S_TGEN_LIMIT, nb (hotLimit (lgGenM (small L).toLMap inl))), (S_TGEN_MARK, nb (hotLimit (lgGenM (small L).toLMap inl) - hotLimit (lgGenM (small L).toLMap inl) / 4)), (ConLecheX86.Hand.Prove.F0.FirstHomes.S_TGEN_FSHIFT, nb (61 - min (Nat.log2 (max (xOf inl / 2 ^ 5) (2 ^ 21))) (lgGenM (small L).toLMap inl)))])
theorem slS_sG (W : BitVec 64) (inl L : Nat) : slS 41 6 W inl L =
    [(S_TGEN_BASE, (at' W W_TGEN_SM)), (S_TGEN_MASK, nb ((2 ^ (lgGenM (small L).toLMap inl) - 1) * 2 ^ EL_LG_GEN)), (S_TGEN_SHIFT, nb (EL_SH_GEN - (lgGenM (small L).toLMap inl))), (S_TGEN_LIMIT, nb (hotLimit (lgGenM (small L).toLMap inl))), (S_TGEN_MARK, nb (hotLimit (lgGenM (small L).toLMap inl) - hotLimit (lgGenM (small L).toLMap inl) / 4)), (ConLecheX86.Hand.Prove.F0.FirstHomes.S_TGEN_FSHIFT, nb (61 - min (Nat.log2 (max (xOf inl / 2 ^ 5) (2 ^ 21))) (lgGenM (small L).toLMap inl)))] := congrFun (congrFun (congrFun slS_sG_fn W) inl) L
#kernel_rfl olS_sG_fn (fun (old : Nat → BitVec 64) => olS 41 6 old)
  (fun (old : Nat → BitVec 64) =>
    [(320, old 320), (328, old 328), (336, old 336), (352, old 352), (2088, old 2088), (3704, old 3704)])
theorem olS_sG (old : Nat → BitVec 64) : olS 41 6 old =
    [(320, old 320), (328, old 328), (336, old 336), (352, old 352), (2088, old 2088), (3704, old 3704)] := congrFun olS_sG_fn old

#kernel_rfl slS_sX_fn (fun (W : BitVec 64) (inl L : Nat) => slS 47 4 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(S_XMAP_BASE, at' W W_XMAP_SM), (S_XMAP_MASK, nb ((2 ^ lgXM (small L) inl - 1) * 2 ^ EL_LG_GEN)), (S_XMAP_SHIFT, nb (EL_SH_GEN - lgXM (small L) inl)), (S_XMAP_LIMIT, nb (2 ^ lgXM (small L) inl / 2))])
theorem slS_sX (W : BitVec 64) (inl L : Nat) : slS 47 4 W inl L =
    [(S_XMAP_BASE, at' W W_XMAP_SM), (S_XMAP_MASK, nb ((2 ^ lgXM (small L) inl - 1) * 2 ^ EL_LG_GEN)), (S_XMAP_SHIFT, nb (EL_SH_GEN - lgXM (small L) inl)), (S_XMAP_LIMIT, nb (2 ^ lgXM (small L) inl / 2))] := congrFun (congrFun (congrFun slS_sX_fn W) inl) L
#kernel_rfl olS_sX_fn (fun (old : Nat → BitVec 64) => olS 47 4 old)
  (fun (old : Nat → BitVec 64) =>
    [(880, old 880), (560, old 560), (568, old 568), (584, old 584)])
theorem olS_sX (old : Nat → BitVec 64) : olS 47 4 old =
    [(880, old 880), (560, old 560), (568, old 568), (584, old 584)] := congrFun olS_sX_fn old

#kernel_rfl slS_sT2_fn (fun (W : BitVec 64) (inl L : Nat) => slS 51 4 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(S_T2M_BASE, at' W W_T2M_SM2), (S_T2M_MASK, nb ((2 ^ lgT2M (small L) inl - 1) * 2 ^ EL_LG_GEN)), (S_T2M_SHIFT, nb (EL_SH_GEN - lgT2M (small L) inl)), (S_T2M_LIMIT, nb (hotLimit (lgT2M (small L) inl)))])
theorem slS_sT2 (W : BitVec 64) (inl L : Nat) : slS 51 4 W inl L =
    [(S_T2M_BASE, at' W W_T2M_SM2), (S_T2M_MASK, nb ((2 ^ lgT2M (small L) inl - 1) * 2 ^ EL_LG_GEN)), (S_T2M_SHIFT, nb (EL_SH_GEN - lgT2M (small L) inl)), (S_T2M_LIMIT, nb (hotLimit (lgT2M (small L) inl)))] := congrFun (congrFun (congrFun slS_sT2_fn W) inl) L
#kernel_rfl olS_sT2_fn (fun (old : Nat → BitVec 64) => olS 51 4 old)
  (fun (old : Nat → BitVec 64) =>
    [(1496, old 1496), (1504, old 1504), (1512, old 1512), (1528, old 1528)])
theorem olS_sT2 (old : Nat → BitVec 64) : olS 51 4 old =
    [(1496, old 1496), (1504, old 1504), (1512, old 1512), (1528, old 1528)] := congrFun olS_sT2_fn old

#kernel_rfl slS_sT1_fn (fun (W : BitVec 64) (inl L : Nat) => slS 55 6 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(S_T1M_BASE, at' W W_T2M_SM), (S_T1M_MASK, nb ((2 ^ lgT1M (small L) inl - 1) * 2 ^ EL_LG_GEN)), (S_T1M_SHIFT, nb (EL_SH_GEN - lgT1M (small L) inl)), (S_T1M_LIMIT, nb (hotLimit (lgT1M (small L) inl))),
     (ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_BASE, at' W ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_SM),
     (ConLecheX86.Hand.Prove.F0.AskLayout.S_ASK_BASE, at' W ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_SM)])
theorem slS_sT1 (W : BitVec 64) (inl L : Nat) : slS 55 6 W inl L =
    [(S_T1M_BASE, at' W W_T2M_SM), (S_T1M_MASK, nb ((2 ^ lgT1M (small L) inl - 1) * 2 ^ EL_LG_GEN)), (S_T1M_SHIFT, nb (EL_SH_GEN - lgT1M (small L) inl)), (S_T1M_LIMIT, nb (hotLimit (lgT1M (small L) inl))),
     (ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_BASE, at' W ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_SM),
     (ConLecheX86.Hand.Prove.F0.AskLayout.S_ASK_BASE, at' W ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_SM)] := congrFun (congrFun (congrFun slS_sT1_fn W) inl) L
#kernel_rfl olS_sT1_fn (fun (old : Nat → BitVec 64) => olS 55 6 old)
  (fun (old : Nat → BitVec 64) =>
    [(1536, old 1536), (1544, old 1544), (1552, old 1552), (1568, old 1568), (1576, old 1576), (3688, old 3688)])
theorem olS_sT1 (old : Nat → BitVec 64) : olS 55 6 old =
    [(1536, old 1536), (1544, old 1544), (1552, old 1552), (1568, old 1568), (1576, old 1576), (3688, old 3688)] := congrFun olS_sT1_fn old

#kernel_rfl slS_sR_fn (fun (W : BitVec 64) (inl L : Nat) => slS 61 5 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR2_BASE, at' W ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_SM), (ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR_ROOM, roomNumW), (S_PAIR_BASE, at' W W_PAIR_SM), (S_PAIR_MASK, nb ((2 ^ lgPairM (small L) inl - 1) * 2 ^ EL_LG_PAIR)), (S_PAIR_SHIFT, nb (EL_SH_PAIR - lgPairM (small L) inl))])
theorem slS_sR (W : BitVec 64) (inl L : Nat) : slS 61 5 W inl L =
    [(ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR2_BASE, at' W ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_SM), (ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR_ROOM, roomNumW), (S_PAIR_BASE, at' W W_PAIR_SM), (S_PAIR_MASK, nb ((2 ^ lgPairM (small L) inl - 1) * 2 ^ EL_LG_PAIR)), (S_PAIR_SHIFT, nb (EL_SH_PAIR - lgPairM (small L) inl))] := congrFun (congrFun (congrFun slS_sR_fn W) inl) L
#kernel_rfl olS_sR_fn (fun (old : Nat → BitVec 64) => olS 61 5 old)
  (fun (old : Nat → BitVec 64) =>
    [(3864, old 3864), (3856, old 3856), (896, old 896), (592, old 592), (600, old 600)])
theorem olS_sR (old : Nat → BitVec 64) : olS 61 5 old =
    [(3864, old 3864), (3856, old 3856), (896, old 896), (592, old 592), (600, old 600)] := congrFun olS_sR_fn old

#kernel_rfl slS_sM_fn (fun (W : BitVec 64) (inl L : Nat) => slS 66 4 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(S_LOCAL_BASE, at' W W_LOCAL_SM), (S_LOCAL_MASK, nb ((2 ^ lgLocal inl - 1) * 2 ^ 5)), (S_LOCAL_SHIFT, nb (59 - lgLocal inl)), (S_LBV_BASE, at' W W_LBV_SM)])
theorem slS_sM (W : BitVec 64) (inl L : Nat) : slS 66 4 W inl L =
    [(S_LOCAL_BASE, at' W W_LOCAL_SM), (S_LOCAL_MASK, nb ((2 ^ lgLocal inl - 1) * 2 ^ 5)), (S_LOCAL_SHIFT, nb (59 - lgLocal inl)), (S_LBV_BASE, at' W W_LBV_SM)] := congrFun (congrFun (congrFun slS_sM_fn W) inl) L
#kernel_rfl olS_sM_fn (fun (old : Nat → BitVec 64) => olS 66 4 old)
  (fun (old : Nat → BitVec 64) =>
    [(1480, old 1480), (656, old 656), (664, old 664), (1488, old 1488)])
theorem olS_sM (old : Nat → BitVec 64) : olS 66 4 old =
    [(1480, old 1480), (656, old 656), (664, old 664), (1488, old 1488)] := congrFun olS_sM_fn old

#kernel_rfl slS_sS_fn (fun (W : BitVec 64) (inl L : Nat) => slS 70 15 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(S_RULET_MASK, nb ((2 ^ lgSideM (small L).toLMap inl - 1) * 2 ^ EL_LG_SIDE)), (S_RULET_SHIFT, nb (EL_SH_SIDE - lgSideM (small L).toLMap inl)), (S_LEQV_MASK, nb ((2 ^ lgSideM (small L).toLMap inl - 1) * 2 ^ EL_LG_SIDE)), (S_LEQV_SHIFT, nb (EL_SH_SIDE - lgSideM (small L).toLMap inl)), (S_INST_MASK, nb ((2 ^ lgInstM (small L) inl - 1) * 2 ^ EL_LG_SIDE)), (S_INST_SHIFT, nb (EL_SH_SIDE - lgInstM (small L) inl)),
     (S_IM_MASK, nb (2 ^ lgInstM (small L) inl * 8 - 32)), (S_IM_MASK2, nb (2 ^ lgInstM (small L) inl * 8 - 64)),
     (S_IM_IDX2, nb (2 ^ lgInstM (small L) inl * 8 - 64) >>> 6), (S_IM_IDX, nb (2 ^ lgInstM (small L) inl * 8 - 32) >>> 5),
     (S_RULET_BASE, at' W W_RULET_SM), (S_LEQV_BASE, at' W W_LEQV_SM), (S_INST_BASE, at' W W_INST_SM), (S_IM_BASE2, at' W W_INST_SM + nb (2 ^ lgInstM (small L) inl * 8)),
     (S_LX_BASE, at' W W_LX)])
theorem slS_sS (W : BitVec 64) (inl L : Nat) : slS 70 15 W inl L =
    [(S_RULET_MASK, nb ((2 ^ lgSideM (small L).toLMap inl - 1) * 2 ^ EL_LG_SIDE)), (S_RULET_SHIFT, nb (EL_SH_SIDE - lgSideM (small L).toLMap inl)), (S_LEQV_MASK, nb ((2 ^ lgSideM (small L).toLMap inl - 1) * 2 ^ EL_LG_SIDE)), (S_LEQV_SHIFT, nb (EL_SH_SIDE - lgSideM (small L).toLMap inl)), (S_INST_MASK, nb ((2 ^ lgInstM (small L) inl - 1) * 2 ^ EL_LG_SIDE)), (S_INST_SHIFT, nb (EL_SH_SIDE - lgInstM (small L) inl)),
     (S_IM_MASK, nb (2 ^ lgInstM (small L) inl * 8 - 32)), (S_IM_MASK2, nb (2 ^ lgInstM (small L) inl * 8 - 64)),
     (S_IM_IDX2, nb (2 ^ lgInstM (small L) inl * 8 - 64) >>> 6), (S_IM_IDX, nb (2 ^ lgInstM (small L) inl * 8 - 32) >>> 5),
     (S_RULET_BASE, at' W W_RULET_SM), (S_LEQV_BASE, at' W W_LEQV_SM), (S_INST_BASE, at' W W_INST_SM), (S_IM_BASE2, at' W W_INST_SM + nb (2 ^ lgInstM (small L) inl * 8)),
     (S_LX_BASE, at' W W_LX)] := congrFun (congrFun (congrFun slS_sS_fn W) inl) L
#kernel_rfl olS_sS_fn (fun (old : Nat → BitVec 64) => olS 70 15 old)
  (fun (old : Nat → BitVec 64) =>
    [(608, old 608), (616, old 616), (624, old 624), (632, old 632), (640, old 640), (648, old 648), (3592, old 3592), (3600, old 3600), (3624, old 3624), (3616, old 3616), (904, old 904), (912, old 912), (920, old 920), (3608, old 3608),
     (3632, old 3632)])
theorem olS_sS (old : Nat → BitVec 64) : olS 70 15 old =
    [(608, old 608), (616, old 616), (624, old 624), (632, old 632), (640, old 640), (648, old 648), (3592, old 3592), (3600, old 3600), (3624, old 3624), (3616, old 3616), (904, old 904), (912, old 912), (920, old 920), (3608, old 3608),
     (3632, old 3632)] := congrFun olS_sS_fn old

#kernel_rfl slS_sZ1_fn (fun (W : BitVec 64) (inl L : Nat) => slS 85 14 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(S_XREC_BASE, at' W W_XREC_SM), (S_XREC_TOP, nb 1), (S_XREC_LIMIT, nb C_XREC_SM), (S_WALK_BASE, at' W W_WALK_SM), (S_BVAR_BASE, at' W W_BVAR), (S_OVLREC_TOP, at' W W_OVLREC), (S_OVLREC_BASE, at' W W_OVLREC), (S_OVL_BASE, at' W W_OVL), (S_OVLMAP_BASE, at' W W_OVLMAP), (S_LIMB_BASE, at' W W_LIMB_SM), (S_LIMB_TOP, at' W W_LIMB_SM), (S_LIMB_CAP, nb (C_LIMB_SM / 2 ^ EL_WORD_SHIFT)), (S_XSTK_TOP, at' W W_XSTK_SM), (S_XSTK_LIMIT, at' W (W_XSTK_SM + C_XSTK_SM))])
theorem slS_sZ1 (W : BitVec 64) (inl L : Nat) : slS 85 14 W inl L =
    [(S_XREC_BASE, at' W W_XREC_SM), (S_XREC_TOP, nb 1), (S_XREC_LIMIT, nb C_XREC_SM), (S_WALK_BASE, at' W W_WALK_SM), (S_BVAR_BASE, at' W W_BVAR), (S_OVLREC_TOP, at' W W_OVLREC), (S_OVLREC_BASE, at' W W_OVLREC), (S_OVL_BASE, at' W W_OVL), (S_OVLMAP_BASE, at' W W_OVLMAP), (S_LIMB_BASE, at' W W_LIMB_SM), (S_LIMB_TOP, at' W W_LIMB_SM), (S_LIMB_CAP, nb (C_LIMB_SM / 2 ^ EL_WORD_SHIFT)), (S_XSTK_TOP, at' W W_XSTK_SM), (S_XSTK_LIMIT, at' W (W_XSTK_SM + C_XSTK_SM))] := congrFun (congrFun (congrFun slS_sZ1_fn W) inl) L
#kernel_rfl olS_sZ1_fn (fun (old : Nat → BitVec 64) => olS 85 14 old)
  (fun (old : Nat → BitVec 64) =>
    [(888, old 888), (552, old 552), (2152, old 2152), (928, old 928), (384, old 384), (544, old 544), (1392, old 1392), (1400, old 1400), (1448, old 1448), (712, old 712), (672, old 672), (720, old 720), (680, old 680), (688, old 688)])
theorem olS_sZ1 (old : Nat → BitVec 64) : olS 85 14 old =
    [(888, old 888), (552, old 552), (2152, old 2152), (928, old 928), (384, old 384), (544, old 544), (1392, old 1392), (1400, old 1400), (1448, old 1448), (712, old 712), (672, old 672), (720, old 720), (680, old 680), (688, old 688)] := congrFun olS_sZ1_fn old

#kernel_rfl slS_sZ2_fn (fun (W : BitVec 64) (inl L : Nat) => slS 99 17 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(S_PBUF_BYTES, nb C_PBUF_SM), (S_TAIL_BASE, at' W W_TAIL_SM), (S_TAIL_LIMIT, at' W (W_TAIL_SM + C_PBUF_SM)), (S_LIST_BASE, at' W W_LISTBUF_SM), (S_LIST_TOP, at' W W_LISTBUF_SM), (S_LIST_LIMIT, at' W (W_LISTBUF_SM + C_PBUF_SM)), (S_IND_BASE, at' W W_INDBUF_SM), (S_IND_TOP, at' W W_INDBUF_SM), (S_IND_LIMIT, at' W (W_INDBUF_SM + C_PBUF_SM)), (S_RULE_BASE, at' W W_RULEBUF_SM), (S_RULE_TOP, at' W W_RULEBUF_SM), (S_RULE_LIMIT, at' W (W_RULEBUF_SM + C_PBUF_SM)), (S_ORD_BASE, at' W W_ORD_SM), (S_ORD_LIMIT, at' W (W_ORD_SM + C_ORD_SM)), (S_STRBUF_BASE, at' W W_STRBUF_SM), (S_STRBUF_BYTES, nb C_STRBUF_SM), (S_STRBUF_LIMIT, at' W (W_STRBUF_SM + C_STRBUF_SM))])
theorem slS_sZ2 (W : BitVec 64) (inl L : Nat) : slS 99 17 W inl L =
    [(S_PBUF_BYTES, nb C_PBUF_SM), (S_TAIL_BASE, at' W W_TAIL_SM), (S_TAIL_LIMIT, at' W (W_TAIL_SM + C_PBUF_SM)), (S_LIST_BASE, at' W W_LISTBUF_SM), (S_LIST_TOP, at' W W_LISTBUF_SM), (S_LIST_LIMIT, at' W (W_LISTBUF_SM + C_PBUF_SM)), (S_IND_BASE, at' W W_INDBUF_SM), (S_IND_TOP, at' W W_INDBUF_SM), (S_IND_LIMIT, at' W (W_INDBUF_SM + C_PBUF_SM)), (S_RULE_BASE, at' W W_RULEBUF_SM), (S_RULE_TOP, at' W W_RULEBUF_SM), (S_RULE_LIMIT, at' W (W_RULEBUF_SM + C_PBUF_SM)), (S_ORD_BASE, at' W W_ORD_SM), (S_ORD_LIMIT, at' W (W_ORD_SM + C_ORD_SM)), (S_STRBUF_BASE, at' W W_STRBUF_SM), (S_STRBUF_BYTES, nb C_STRBUF_SM), (S_STRBUF_LIMIT, at' W (W_STRBUF_SM + C_STRBUF_SM))] := congrFun (congrFun (congrFun slS_sZ2_fn W) inl) L
#kernel_rfl olS_sZ2_fn (fun (old : Nat → BitVec 64) => olS 99 17 old)
  (fun (old : Nat → BitVec 64) =>
    [(2168, old 2168), (744, old 744), (1224, old 1224), (752, old 752), (760, old 760), (768, old 768), (776, old 776), (784, old 784), (792, old 792), (800, old 800), (808, old 808), (816, old 816), (824, old 824), (832, old 832), (1616, old 1616), (2176, old 2176), (1232, old 1232)])
theorem olS_sZ2 (old : Nat → BitVec 64) : olS 99 17 old =
    [(2168, old 2168), (744, old 744), (1224, old 1224), (752, old 752), (760, old 760), (768, old 768), (776, old 776), (784, old 784), (792, old 792), (800, old 800), (808, old 808), (816, old 816), (824, old 824), (832, old 832), (1616, old 1616), (2176, old 2176), (1232, old 1232)] := congrFun olS_sZ2_fn old

#kernel_rfl slS_sZ3_fn (fun (W : BitVec 64) (inl L : Nat) => slS 116 15 W inl L)
  (fun (W : BitVec 64) (inl L : Nat) =>
    [(S_IB_BASE, at' W W_IB_SM), (S_IB_TOP, at' W W_IB_SM), (S_IB_LIMIT, at' W (W_IB_SM + C_IB_SM)), (S_DECL_BASE, at' W W_DECL_SM), (S_DECL_CAP, nb C_DECL_SM), (S_BLOCK_BASE, at' W W_BLOCK_SM), (S_BLOCK_CAP, nb C_BLOCK_SM), (S_ORDER_BASE, at' W W_ORDER_SM), (S_PN_BASE, at' W W_PN), (S_ENV_BASE, at' W W_ENV_SM), (S_ENV_LIMIT, at' W (W_ENV_SM + C_ENV_SM)), (S_ENV_TOP, at' W (W_ENV_SM + EL_ENV_FIRST)), (S_ENV_SCAN, at' W (W_ENV_SM + EL_ENV_FIRST)), (S_STACK_TOP, at' W W_STACK_HI_SM), (S_STACK_LIMIT, at' W (W_STACK_LO + C_STACK_SLACK))])
theorem slS_sZ3 (W : BitVec 64) (inl L : Nat) : slS 116 15 W inl L =
    [(S_IB_BASE, at' W W_IB_SM), (S_IB_TOP, at' W W_IB_SM), (S_IB_LIMIT, at' W (W_IB_SM + C_IB_SM)), (S_DECL_BASE, at' W W_DECL_SM), (S_DECL_CAP, nb C_DECL_SM), (S_BLOCK_BASE, at' W W_BLOCK_SM), (S_BLOCK_CAP, nb C_BLOCK_SM), (S_ORDER_BASE, at' W W_ORDER_SM), (S_PN_BASE, at' W W_PN), (S_ENV_BASE, at' W W_ENV_SM), (S_ENV_LIMIT, at' W (W_ENV_SM + C_ENV_SM)), (S_ENV_TOP, at' W (W_ENV_SM + EL_ENV_FIRST)), (S_ENV_SCAN, at' W (W_ENV_SM + EL_ENV_FIRST)), (S_STACK_TOP, at' W W_STACK_HI_SM), (S_STACK_LIMIT, at' W (W_STACK_LO + C_STACK_SLACK))] := congrFun (congrFun (congrFun slS_sZ3_fn W) inl) L
#kernel_rfl olS_sZ3_fn (fun (old : Nat → BitVec 64) => olS 116 15 old)
  (fun (old : Nat → BitVec 64) =>
    [(936, old 936), (944, old 944), (952, old 952), (1080, old 1080), (1096, old 1096), (1112, old 1112), (1128, old 1128), (1192, old 1192), (840, old 840), (1248, old 1248), (1264, old 1264), (1256, old 1256), (1272, old 1272), (1216, old 1216), (56, old 56)])
theorem olS_sZ3 (old : Nat → BitVec 64) : olS 116 15 old =
    [(936, old 936), (944, old 944), (952, old 952), (1080, old 1080), (1096, old 1096), (1112, old 1112), (1128, old 1128), (1192, old 1192), (840, old 840), (1248, old 1248), (1264, old 1264), (1256, old 1256), (1272, old 1272), (1216, old 1216), (56, old 56)] := congrFun olS_sZ3_fn old

#kernel_rfl slS_sW_fn (fun (W : BitVec 64) (inl L : Nat) => slS 131 1 W inl L) (fun (_ : BitVec 64) (inl L : Nat) => [(S_XMLIM, nb (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (small L) inl))])
/-! The table before the last chunk and the contract's: they differ in the third word alone. -/
#kernel_rfl lS_lSv_fn (fun (W : BitVec 64) (inl L : Nat) => lS W inl L) (fun (W : BitVec 64) (inl L : Nat) => lSv (nb (ConLecheX86.Hand.Prove.F0.XlimWord.capM (small L) inl)) W inl L)
#kernel_rfl slSv_cap_fn (fun (v W : BitVec 64) (inl L : Nat) => ((wsT offsSm (lSv v W inl L)).drop 2).take 1) (fun (v _ : BitVec 64) (_ _ : Nat) => [(S_IDMAP_CAP, v)])
#kernel_rfl slSv_last_fn (fun (v W : BitVec 64) (inl L : Nat) => ((wsT offsSm (lSv v W inl L)).drop 131).take 1) (fun (_ _ : BitVec 64) (inl L : Nat) => [(S_XMLIM, nb (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (small L) inl))])
#kernel_rfl slRest_fn (fun (v W : BitVec 64) (inl L : Nat) => slRest (lSv v W inl L)) (fun (_ W : BitVec 64) (inl L : Nat) => slRest (lSv 0#64 W inl L))
#kernel_rfl olS_sW_fn (fun (old : Nat → BitVec 64) => olS 131 1 old) (fun (old : Nat → BitVec 64) => [(4048, old 4048)])
theorem olS_sW (old : Nat → BitVec 64) : olS 131 1 old = [(4048, old 4048)] := congrFun olS_sW_fn old

set_option maxRecDepth 10000

macro "el_post" : tactic => `(tactic| simp only [cellsAt, at', ARENA_TOP_INIT, C_ARENA_WORDS, C_BLOCK, C_BLOCK_SM, C_DECL, C_DECL_SM, C_ENV, C_ENV_SM, C_HOISTIX, C_HOISTIX_SM, C_IB, C_IB_SM, C_IDMAP, C_IDMAP_SM, C_LIMB, C_LIMB_SM, C_ORD, C_ORD_SM, C_PBUF, C_PBUF_SM, C_STACK_SLACK, C_STRBUF, C_STRBUF_SM, C_XREC, C_XREC_SM, C_XSTK, C_XSTK_SM, EL_ENV_FIRST, EL_LG_GEN, EL_LG_HOT, EL_LG_PAIR, EL_LG_SIDE, EL_SH_GEN, EL_SH_HOT, EL_SH_PAIR, EL_SH_SIDE, EL_WORD_SHIFT, S_ARENA_B, S_ARENA_END, S_ARENA_LIMIT, ConLecheX86.F2.Prove.F0.LayoutJoinM.S_ARENA_LIMIT_APP, S_ARENA_TOP, S_BLOCK_BASE, S_BLOCK_CAP, S_BVAR_BASE, S_DECL_BASE, S_DECL_CAP, S_EMAP_BASE, S_ENV_BASE, S_ENV_LIMIT, S_ENV_SCAN, S_ENV_TOP, S_HOISTIX_BASE, S_HOISTIX_BYTES, S_IB_BASE, S_IB_LIMIT, S_IB_TOP, S_IDMAP_CAP, S_IND_BASE, S_IND_LIMIT, S_IND_TOP, S_INST_BASE, S_INST_MASK, S_INST_SHIFT, S_LBV_BASE, S_LEQV_BASE, S_LEQV_MASK, S_LEQV_SHIFT, S_LIMB_BASE, S_LIMB_CAP, S_LIMB_TOP, S_LIST_BASE, S_LIST_LIMIT, S_LIST_TOP, S_LMAP_BASE, S_LOCAL_BASE, S_LOCAL_MASK, S_LOCAL_SHIFT, S_NMAP_BASE, S_ORDER_BASE, S_ORD_BASE, S_ORD_LIMIT, S_OVLMAP_BASE, S_OVLREC_BASE, S_OVLREC_TOP, S_OVL_BASE, S_OVL_GEN, S_PAIR_BASE, S_PAIR_MASK, S_PAIR_SHIFT, S_PBUF_BYTES, S_PN_BASE, S_PROMO_LIMIT, S_PROMO_TOP, S_RULET_BASE, S_RULET_MASK, S_RULET_SHIFT, S_RULE_BASE, S_RULE_LIMIT, S_RULE_TOP, S_SCR_BASE, S_SCR_MARK, S_SMALL, S_STACK_LIMIT, S_STACK_TOP, S_STRBUF_BASE, S_STRBUF_BYTES, S_STRBUF_LIMIT, S_TAIL_BASE, S_TAIL_LIMIT, S_TAPP_BASE, S_TAPP_LIMIT, S_TAPP_MARKR, S_TAPP_MASK, S_TAPP_ROOM, S_TAPP_SHIFT, S_TGEN_BASE, S_TGEN_LIMIT, S_TGEN_MARK, S_TGEN_MASK, S_TGEN_SHIFT, S_TLAM_BASE, S_TLAM_LIMIT, S_TLAM_MARKR, S_TLAM_ROOM, S_TLAM_MASK, S_TLAM_SHIFT, S_TPI_BASE, S_TPI_LIMIT, S_TPI_MARKR, S_TPI_ROOM, S_TPI_MASK, S_TPI_SHIFT, S_WALK_BASE, S_XMAP_BASE, S_XMAP_LIMIT, S_XMAP_MASK, S_XMAP_SHIFT, S_XREC_BASE, S_XREC_LIMIT, S_XREC_TOP, S_XSTK_LIMIT, S_XSTK_TOP, W_ARENA, W_ARENA_SM, W_BLOCK, W_BLOCK_SM, W_BVAR, W_DECL, W_DECL_SM, W_EMAP, W_ENV, W_ENV_SM, W_HOISTIX, W_IB, W_IB_SM, W_INDBUF, W_INDBUF_SM, W_INST, W_INST_SM, W_LBV, W_LBV_SM, W_LEQV, W_LEQV_SM, W_LIMB, W_LIMB_SM, W_LISTBUF, W_LISTBUF_SM, W_LMAP, W_LOCAL, W_LOCAL_SM, W_NMAP, W_ORD, W_ORDER, W_ORDER_SM, W_ORD_SM, W_OVL, W_OVLMAP, W_OVLREC, W_PAIR, W_PAIR_SM, W_PN, W_RULEBUF, W_RULEBUF_SM, W_RULET, W_RULET_SM, W_STACK_HI, W_STACK_HI_SM, W_STACK_LO, W_STRBUF, W_STRBUF_SM, W_TAIL, W_TAIL_SM, W_TAPP, W_TAPP_SM, W_TGEN, W_TGEN_SM, W_TLAM, W_TLAM_SM, W_TPI, W_TPI_SM, W_WALK, W_WALK_SM, W_XMAP, W_XMAP_SM, W_XREC, W_XREC_SM, W_XSTK, W_XSTK_SM, u32At, limOf, S_TAPP_MASKI, S_TAPP_SHIFTI, S_TAPP_CAP, ConLecheX86.F2.Model.Layout.S_TLAM_MASKI, ConLecheX86.F2.Model.Layout.S_TLAM_CAP, ConLecheX86.F2.Model.Layout.S_TPI_MASKI, ConLecheX86.F2.Model.Layout.S_TPI_CAP, S_HSAT, HEIGHT_FIELD, OFF_B1, S_T2M_BASE, S_T2M_MASK, S_T2M_SHIFT, S_T2M_LIMIT, S_T1M_BASE, S_T1M_MASK, S_T1M_SHIFT, S_T1M_LIMIT, W_T2M, W_T1M, W_T2M_SM, W_T2M_SM2, C_T2M_SM_SZLOG, C_T1M_SM_LOG, C_T2M_SM_LOG, EL_UNIT_SHIFT, EL_LOAD_SHIFT, XM_SLOT_BYTES,
  S_IM_MASK, S_IM_MASK2, S_IM_IDX, S_IM_IDX2, S_IM_BASE2, S_LX_BASE, W_LX,
  ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_BASE, ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL, ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_SM,
  ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR2_BASE, ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR_ROOM, ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_FULL, ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_SM, roomNumW, ConLecheX86.Hand.Prove.F0.XlimWord.S_XMLIM,
  ConLecheX86.Hand.Prove.F0.FirstHomes.S_TGEN_FSHIFT, ConLecheX86.Hand.Prove.F0.AskLayout.S_ASK_BASE, ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_FULL, ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_SM,
  Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceDiv, Nat.reduceSub])

/-- The keeps of a chunk's end state (no register the rest reads is written). -/
macro "el_keeps" : term => `(keeps_of _)

end ConLecheX86.F2.Prove.F0.LayoutJoin
