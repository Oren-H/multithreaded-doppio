import ConLecheX86Text.Version14
import ConLecheX86Text.Checker5
import ConLecheX86.Isa.RoImage
import ConLecheX86.Isa.DirImageLit169
import ConLecheX86.Compose.RoSplit249
import ConLecheX86.Prove.F1.PfNat
import ConLecheX86.Prove.F1.PsView
import ConLecheX86.Prove.F1.PgTables
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.Desc
import ConLecheX86.Prove.F9.RoChunks113
import ConLecheX86Text.F2
import ConLecheX86.F2.Roots.TieRodata

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open ConLecheX86.Text
open ConLecheX86.Prove.F9.RoChunks (litOf litDir litBytes dirImage_lit runBytes_lits peel shuffle_2
  shuffle_3 shuffle_4)

namespace ConLecheX86.F2.Prove.F9.RoChunks

/-! ## The real `.rodata`: where its groups stand -/

/-- The `.rodata` has at least the 5,526 directives of the text's own tables. -/
theorem rodata_length : 5526 ≤ ConLecheX86.Text.Version14.rodata.length := ConLecheX86.F2.Roots.TieRodata.length_f2

/-- **The `.rodata` holds no instruction** (`TieRodata.rodata_data_f2`). -/
theorem rodata_data : ∀ d ∈ ConLecheX86.Text.Version14.rodata, isInstrDir d = false :=
  ConLecheX86.F2.Roots.TieRodata.rodata_data_f2

theorem shuffle_groupsT (c p n k d b h r t1 t2 t3 t4 t5 m cl tl : SepProp) :
    c ∗ p ∗ n ∗ k ∗ d ∗ b ∗ h ∗ r ∗ t1 ∗ t2 ∗ t3 ∗ t4 ∗ t5 ∗ m ∗ cl ∗ tl =
      n ∗ ((k ∗ d ∗ b ∗ h ∗ r) ∗ ((t1 ∗ t2 ∗ t3 ∗ t4 ∗ t5) ∗ (cl ∗ (c ∗ (p ∗ (m ∗ tl)))))) := by
  ac_rfl

theorem lab_nil : ConLecheX86.Text.Version14.rodata[3052]? = some (.label "pf_nat__nil") := by decide +kernel
theorem lab_keys : ConLecheX86.Text.Version14.rodata[3069]? = some (.label "pg_line__keys") := by decide +kernel
theorem lab_desc : ConLecheX86.Text.Version14.rodata[3232]? = some (.label "pg_line__desc") := by decide +kernel
theorem lab_binfo : ConLecheX86.Text.Version14.rodata[3557]? = some (.label "pg_line__binfo") := by decide +kernel
theorem lab_hstr : ConLecheX86.Text.Version14.rodata[3574]? = some (.label "pg_line__hstr") := by decide +kernel
theorem lab_hreg : ConLecheX86.Text.Version14.rodata[3583]? = some (.label "pg_line__hreg") := by decide +kernel
theorem lab_type : ConLecheX86.Text.Version14.rodata[3588]? = some (.label "pi_desc__tab_type") := by decide +kernel
theorem lab_ctor : ConLecheX86.Text.Version14.rodata[3721]? = some (.label "pi_desc__tab_ctor") := by decide +kernel
theorem lab_rec : ConLecheX86.Text.Version14.rodata[3790]? = some (.label "pi_desc__tab_rec") := by decide +kernel
theorem lab_rule : ConLecheX86.Text.Version14.rodata[3883]? = some (.label "pi_desc__tab_rule") := by decide +kernel
theorem lab_ind : ConLecheX86.Text.Version14.rodata[3912]? = some (.label "pi_desc__tab_ind") := by decide +kernel
theorem lab_cls : ConLecheX86.Text.Version14.rodata[5013]? = some (.label "ps_str__cls") := by decide +kernel

/-! ## What the runs hold: one literal list per run, its bytes compared with the chunk's -/

def nilLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 3053).take 16).filterMap litOf
def keysLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 3070).take 162).filterMap litOf
def descLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 3233).take 324).filterMap litOf
def binfoLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 3558).take 16).filterMap litOf
def hstrLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 3575).take 8).filterMap litOf
def hregLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 3584).take 4).filterMap litOf
def typeLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 3589).take 132).filterMap litOf
def ctorLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 3722).take 68).filterMap litOf
def recLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 3791).take 92).filterMap litOf
def ruleLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 3884).take 28).filterMap litOf
def indLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 3913).take 44).filterMap litOf
def clsLits : List (Nat × Int64) := ((ConLecheX86.Text.Version14.rodata.drop 5014).take 512).filterMap litOf

theorem nil_run : (ConLecheX86.Text.Version14.rodata.drop 3053).take 16 = nilLits.map litDir := by decide +kernel
theorem keys_run : (ConLecheX86.Text.Version14.rodata.drop 3070).take 162 = keysLits.map litDir := by decide +kernel
theorem desc_run : (ConLecheX86.Text.Version14.rodata.drop 3233).take 324 = descLits.map litDir := by decide +kernel
theorem binfo_run : (ConLecheX86.Text.Version14.rodata.drop 3558).take 16 = binfoLits.map litDir := by decide +kernel
theorem hstr_run : (ConLecheX86.Text.Version14.rodata.drop 3575).take 8 = hstrLits.map litDir := by decide +kernel
theorem hreg_run : (ConLecheX86.Text.Version14.rodata.drop 3584).take 4 = hregLits.map litDir := by decide +kernel
theorem type_run : (ConLecheX86.Text.Version14.rodata.drop 3589).take 132 = typeLits.map litDir := by decide +kernel
theorem ctor_run : (ConLecheX86.Text.Version14.rodata.drop 3722).take 68 = ctorLits.map litDir := by decide +kernel
theorem rec_run : (ConLecheX86.Text.Version14.rodata.drop 3791).take 92 = recLits.map litDir := by decide +kernel
theorem rule_run : (ConLecheX86.Text.Version14.rodata.drop 3884).take 28 = ruleLits.map litDir := by decide +kernel
theorem ind_run : (ConLecheX86.Text.Version14.rodata.drop 3913).take 44 = indLits.map litDir := by decide +kernel
theorem cls_run : (ConLecheX86.Text.Version14.rodata.drop 5014).take 512 = clsLits.map litDir := by decide +kernel

open ConLecheX86.Prove.F1 in
theorem nil_bytes : nilLits.flatMap litBytes = ConLecheX86.Prove.F1.PsView.nilBytes := by decide +kernel
open ConLecheX86.Prove.F1 in
theorem keys_bytes : keysLits.flatMap litBytes = unpackL ConLecheX86.Prove.F1.PgTables.keysW := by decide +kernel
open ConLecheX86.Prove.F1 in
theorem desc_bytes : descLits.flatMap litBytes = unpackL ConLecheX86.Prove.F1.PgTables.descW := by decide +kernel
open ConLecheX86.Prove.F1 in
theorem binfo_bytes : binfoLits.flatMap litBytes = unpackL ConLecheX86.Prove.F1.PgTables.binfoW := by decide +kernel
open ConLecheX86.Prove.F1 in
theorem hstr_bytes : hstrLits.flatMap litBytes = unpackL ConLecheX86.Prove.F1.PgTables.hstrW := by decide +kernel
open ConLecheX86.Prove.F1 in
theorem hreg_bytes : hregLits.flatMap litBytes = unpackL ConLecheX86.Prove.F1.PgTables.hregW := by decide +kernel
open ConLecheX86.Prove.F1 in
theorem type_bytes : typeLits.flatMap litBytes = unpackL (ConLecheX86.Prove.F1.Desc.descWords 1) := by decide +kernel
open ConLecheX86.Prove.F1 in
theorem ctor_bytes : ctorLits.flatMap litBytes = unpackL (ConLecheX86.Prove.F1.Desc.descWords 2) := by decide +kernel
open ConLecheX86.Prove.F1 in
theorem rec_bytes : recLits.flatMap litBytes = unpackL (ConLecheX86.Prove.F1.Desc.descWords 3) := by decide +kernel
open ConLecheX86.Prove.F1 in
theorem rule_bytes : ruleLits.flatMap litBytes = unpackL (ConLecheX86.Prove.F1.Desc.descWords 4) := by decide +kernel
open ConLecheX86.Prove.F1 in
theorem ind_bytes : indLits.flatMap litBytes = unpackL (ConLecheX86.Prove.F1.Desc.descWords 5) := by decide +kernel
open ConLecheX86.Prove.F1 in
theorem cls_bytes : clsLits.flatMap litBytes = ConLecheX86.Prove.F1.PsStr.clsBytes := by decide +kernel

section
variable [XHost] {code : Program} {k0 k1 : Nat}

open ConLecheX86.Prove.F1

/-- The image of the `.rodata` outside the twelve groups and of the code: what `roFix_keep`'s frames hold. -/
def restImg (code : Program) (k0 k1 : Nat) : SepProp :=
  imageFrom (fun n => Host.addrOf (k0 + n)) code 0 ∗
    (imageFrom (fun n => Host.addrOf (k1 + n)) (ConLecheX86.Text.Version14.rodata.take 3052) 0 ∗
      (imageFrom (fun n => Host.addrOf (k1 + n)) ((ConLecheX86.Text.Version14.rodata.drop 3957).take 1056) 3957 ∗
        imageFrom (fun n => Host.addrOf (k1 + n)) (ConLecheX86.Text.Version14.rodata.drop 5526) 5526))

theorem descAddr_1 : ConLecheX86.Prove.F1.Desc.descAddr 1 = (Kraken.Labels.label! "pi_desc__tab_type").toBitVec := rfl
theorem descAddr_2 : ConLecheX86.Prove.F1.Desc.descAddr 2 = (Kraken.Labels.label! "pi_desc__tab_ctor").toBitVec := rfl
theorem descAddr_3 : ConLecheX86.Prove.F1.Desc.descAddr 3 = (Kraken.Labels.label! "pi_desc__tab_rec").toBitVec := rfl
theorem descAddr_4 : ConLecheX86.Prove.F1.Desc.descAddr 4 = (Kraken.Labels.label! "pi_desc__tab_rule").toBitVec := rfl
theorem descAddr_5 : ConLecheX86.Prove.F1.Desc.descAddr 5 = (Kraken.Labels.label! "pi_desc__tab_ind").toBitVec := rfl

/-- **The text's image with the four chunks of `roFix_keep` taken out**, each in the chunk's own form, the rest of
the image (`restImg`) as the frame. -/
theorem textImage_groups (hro : Code ConLecheX86.Text.Version14.rodata k1) :
    textImage code ConLecheX86.Text.Version14.rodata k0 k1 =
      (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ (ConLecheX86.Prove.F1.PgTables.TabImg ∗ (ConLecheX86.Prove.F1.Desc.DescImg ∗
        ((ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ restImg code k0 k1))) := by
  have hL := rodata_length
  have h0 : imageFrom (fun n => Host.addrOf (k1 + n)) ConLecheX86.Text.Version14.rodata 0 =
      imageFrom (fun n => Host.addrOf (k1 + n)) (ConLecheX86.Text.Version14.rodata.take 3052) 0 ∗
        imageFrom (fun n => Host.addrOf (k1 + n)) (ConLecheX86.Text.Version14.rodata.drop 3052) 3052 := by
    conv => lhs; rw [← List.take_append_drop 3052 ConLecheX86.Text.Version14.rodata]
    rw [imageFrom_append, List.length_take,
      Nat.min_eq_left (show 3052 ≤ ConLecheX86.Text.Version14.rodata.length by omega)]
    all_goals rfl
  have h1 : imageFrom (fun n => Host.addrOf (k1 + n)) (ConLecheX86.Text.Version14.rodata.drop 3957) 3957 =
      imageFrom (fun n => Host.addrOf (k1 + n)) ((ConLecheX86.Text.Version14.rodata.drop 3957).take 1056) 3957 ∗
        imageFrom (fun n => Host.addrOf (k1 + n)) (ConLecheX86.Text.Version14.rodata.drop 5013) 5013 := by
    conv => lhs; rw [← List.take_append_drop 1056 (ConLecheX86.Text.Version14.rodata.drop 3957)]
    rw [imageFrom_append, List.drop_drop, List.length_take, List.length_drop,
      Nat.min_eq_left (show 1056 ≤ ConLecheX86.Text.Version14.rodata.length - 3957 by omega)]
    all_goals rfl
  rw [textImage_eq, h0,
    peel (m := 16) (j := 3069) hro rodata_data lab_nil rfl (by omega) rfl,
    peel (m := 162) (j := 3232) hro rodata_data lab_keys rfl (by omega) rfl,
    peel (m := 324) (j := 3557) hro rodata_data lab_desc rfl (by omega) rfl,
    peel (m := 16) (j := 3574) hro rodata_data lab_binfo rfl (by omega) rfl,
    peel (m := 8) (j := 3583) hro rodata_data lab_hstr rfl (by omega) rfl,
    peel (m := 4) (j := 3588) hro rodata_data lab_hreg rfl (by omega) rfl,
    peel (m := 132) (j := 3721) hro rodata_data lab_type rfl (by omega) rfl,
    peel (m := 68) (j := 3790) hro rodata_data lab_ctor rfl (by omega) rfl,
    peel (m := 92) (j := 3883) hro rodata_data lab_rec rfl (by omega) rfl,
    peel (m := 28) (j := 3912) hro rodata_data lab_rule rfl (by omega) rfl,
    peel (m := 44) (j := 3957) hro rodata_data lab_ind rfl (by omega) rfl, h1,
    peel (m := 512) (j := 5526) hro rodata_data lab_cls rfl (by omega) rfl,
    nil_run, keys_run, desc_run, binfo_run, hstr_run, hreg_run, type_run, ctor_run, rec_run, rule_run,
    ind_run, cls_run]
  rw [runBytes_lits, runBytes_lits, runBytes_lits, runBytes_lits, runBytes_lits, runBytes_lits, runBytes_lits,
    runBytes_lits, runBytes_lits, runBytes_lits, runBytes_lits, runBytes_lits,
    nil_bytes, keys_bytes, desc_bytes, binfo_bytes, hstr_bytes, hreg_bytes, type_bytes,
    ctor_bytes, rec_bytes, rule_bytes, ind_bytes, cls_bytes,
    ← pointsToWords64RO_eq_pointsToBytesRO _ ConLecheX86.Prove.F1.PgTables.keysW,
    ← pointsToWords64RO_eq_pointsToBytesRO _ ConLecheX86.Prove.F1.PgTables.descW,
    ← pointsToWords64RO_eq_pointsToBytesRO _ ConLecheX86.Prove.F1.PgTables.binfoW,
    ← pointsToWords64RO_eq_pointsToBytesRO _ ConLecheX86.Prove.F1.PgTables.hstrW,
    ← pointsToWords64RO_eq_pointsToBytesRO _ ConLecheX86.Prove.F1.PgTables.hregW,
    ← pointsToWords64RO_eq_pointsToBytesRO _ (ConLecheX86.Prove.F1.Desc.descWords 1),
    ← pointsToWords64RO_eq_pointsToBytesRO _ (ConLecheX86.Prove.F1.Desc.descWords 2),
    ← pointsToWords64RO_eq_pointsToBytesRO _ (ConLecheX86.Prove.F1.Desc.descWords 3),
    ← pointsToWords64RO_eq_pointsToBytesRO _ (ConLecheX86.Prove.F1.Desc.descWords 4),
    ← pointsToWords64RO_eq_pointsToBytesRO _ (ConLecheX86.Prove.F1.Desc.descWords 5)]
  rw [ConLecheX86.Prove.F1.PgTables.TabImg_def, ConLecheX86.Prove.F1.Desc.DescImg, descAddr_1, descAddr_2, descAddr_3, descAddr_4, descAddr_5]
  rw [restImg]
  exact shuffle_groupsT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **`roFix_keep`'s `hn`** at the real `.rodata`. -/
theorem nil_chunk (hro : Code ConLecheX86.Text.Version14.rodata k1) :
    ∃ X, textImage code ConLecheX86.Text.Version14.rodata k0 k1 = (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ X :=
  ⟨_, textImage_groups hro⟩

/-- **`roFix_keep`'s `ht`** at the real `.rodata`. -/
theorem tab_chunk (hro : Code ConLecheX86.Text.Version14.rodata k1) :
    ∃ X, textImage code ConLecheX86.Text.Version14.rodata k0 k1 = ConLecheX86.Prove.F1.PgTables.TabImg ∗ X :=
  ⟨(ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ (ConLecheX86.Prove.F1.Desc.DescImg ∗ ((ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ restImg code k0 k1)),
    by rw [textImage_groups hro]; exact shuffle_2 _ _ _⟩

/-- **`roFix_keep`'s `hd`** at the real `.rodata`. -/
theorem desc_chunk (hro : Code ConLecheX86.Text.Version14.rodata k1) :
    ∃ X, textImage code ConLecheX86.Text.Version14.rodata k0 k1 = ConLecheX86.Prove.F1.Desc.DescImg ∗ X :=
  ⟨(ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ (ConLecheX86.Prove.F1.PgTables.TabImg ∗ ((ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ restImg code k0 k1)),
    by rw [textImage_groups hro]; exact shuffle_3 _ _ _ _⟩

/-- **`roFix_keep`'s `hc`** at the real `.rodata`. -/
theorem cls_chunk (hro : Code ConLecheX86.Text.Version14.rodata k1) :
    ∃ X, textImage code ConLecheX86.Text.Version14.rodata k0 k1 = (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ X :=
  ⟨(ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ (ConLecheX86.Prove.F1.PgTables.TabImg ∗ (ConLecheX86.Prove.F1.Desc.DescImg ∗ restImg code k0 k1)),
    by rw [textImage_groups hro]; exact shuffle_4 _ _ _ _ _⟩

end

end ConLecheX86.F2.Prove.F9.RoChunks
