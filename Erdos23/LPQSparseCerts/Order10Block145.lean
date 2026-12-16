module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3480 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10131,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (2, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3480_valid : lpqSparseCertificateCheck lpqOrder10Cert3480 = true := by
  decide +kernel

def lpqOrder10Cert3481 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10132,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3481_valid : lpqSparseCertificateCheck lpqOrder10Cert3481 = true := by
  decide +kernel

def lpqOrder10Cert3482 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10133,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3482_valid : lpqSparseCertificateCheck lpqOrder10Cert3482 = true := by
  decide +kernel

def lpqOrder10Cert3483 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10135,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3483_valid : lpqSparseCertificateCheck lpqOrder10Cert3483 = true := by
  decide +kernel

def lpqOrder10Cert3484 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10139,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 9)],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3484_valid : lpqSparseCertificateCheck lpqOrder10Cert3484 = true := by
  decide +kernel

def lpqOrder10Cert3485 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10140,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3485_valid : lpqSparseCertificateCheck lpqOrder10Cert3485 = true := by
  decide +kernel

def lpqOrder10Cert3486 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10141,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 9)],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3486_valid : lpqSparseCertificateCheck lpqOrder10Cert3486 = true := by
  decide +kernel

def lpqOrder10Cert3487 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10142,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3487_valid : lpqSparseCertificateCheck lpqOrder10Cert3487 = true := by
  decide +kernel

def lpqOrder10Cert3488 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10143,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3488_valid : lpqSparseCertificateCheck lpqOrder10Cert3488 = true := by
  decide +kernel

def lpqOrder10Cert3489 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10144,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3489_valid : lpqSparseCertificateCheck lpqOrder10Cert3489 = true := by
  decide +kernel

def lpqOrder10Cert3490 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10145,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3490_valid : lpqSparseCertificateCheck lpqOrder10Cert3490 = true := by
  decide +kernel

def lpqOrder10Cert3491 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10146,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3491_valid : lpqSparseCertificateCheck lpqOrder10Cert3491 = true := by
  decide +kernel

def lpqOrder10Cert3492 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10165,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3492_valid : lpqSparseCertificateCheck lpqOrder10Cert3492 = true := by
  decide +kernel

def lpqOrder10Cert3493 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10166,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3493_valid : lpqSparseCertificateCheck lpqOrder10Cert3493 = true := by
  decide +kernel

def lpqOrder10Cert3494 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10167,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3494_valid : lpqSparseCertificateCheck lpqOrder10Cert3494 = true := by
  decide +kernel

def lpqOrder10Cert3495 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10168,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3495_valid : lpqSparseCertificateCheck lpqOrder10Cert3495 = true := by
  decide +kernel

def lpqOrder10Cert3496 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10169,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3496_valid : lpqSparseCertificateCheck lpqOrder10Cert3496 = true := by
  decide +kernel

def lpqOrder10Cert3497 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10170,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3497_valid : lpqSparseCertificateCheck lpqOrder10Cert3497 = true := by
  decide +kernel

def lpqOrder10Cert3498 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10171,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3498_valid : lpqSparseCertificateCheck lpqOrder10Cert3498 = true := by
  decide +kernel

def lpqOrder10Cert3499 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10190,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3499_valid : lpqSparseCertificateCheck lpqOrder10Cert3499 = true := by
  decide +kernel

def lpqOrder10Cert3500 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10195,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3500_valid : lpqSparseCertificateCheck lpqOrder10Cert3500 = true := by
  decide +kernel

def lpqOrder10Cert3501 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10196,
  edges := [(0, 5), (0, 9), (1, 5), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3501_valid : lpqSparseCertificateCheck lpqOrder10Cert3501 = true := by
  decide +kernel

def lpqOrder10Cert3502 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10201,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3502_valid : lpqSparseCertificateCheck lpqOrder10Cert3502 = true := by
  decide +kernel

def lpqOrder10Cert3503 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10202,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3503_valid : lpqSparseCertificateCheck lpqOrder10Cert3503 = true := by
  decide +kernel

end Erdos23
