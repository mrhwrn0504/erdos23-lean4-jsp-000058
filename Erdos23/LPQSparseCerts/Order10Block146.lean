module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3504 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10203,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3504_valid : lpqSparseCertificateCheck lpqOrder10Cert3504 = true := by
  decide +kernel

def lpqOrder10Cert3505 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10290,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3505_valid : lpqSparseCertificateCheck lpqOrder10Cert3505 = true := by
  decide +kernel

def lpqOrder10Cert3506 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10292,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3506_valid : lpqSparseCertificateCheck lpqOrder10Cert3506 = true := by
  decide +kernel

def lpqOrder10Cert3507 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10293,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3507_valid : lpqSparseCertificateCheck lpqOrder10Cert3507 = true := by
  decide +kernel

def lpqOrder10Cert3508 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10294,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3508_valid : lpqSparseCertificateCheck lpqOrder10Cert3508 = true := by
  decide +kernel

def lpqOrder10Cert3509 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10295,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3509_valid : lpqSparseCertificateCheck lpqOrder10Cert3509 = true := by
  decide +kernel

def lpqOrder10Cert3510 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10302,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3510_valid : lpqSparseCertificateCheck lpqOrder10Cert3510 = true := by
  decide +kernel

def lpqOrder10Cert3511 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10308,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3511_valid : lpqSparseCertificateCheck lpqOrder10Cert3511 = true := by
  decide +kernel

def lpqOrder10Cert3512 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10309,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3512_valid : lpqSparseCertificateCheck lpqOrder10Cert3512 = true := by
  decide +kernel

def lpqOrder10Cert3513 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10310,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3513_valid : lpqSparseCertificateCheck lpqOrder10Cert3513 = true := by
  decide +kernel

def lpqOrder10Cert3514 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10311,
  edges := [(0, 5), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (3, 6), (3, 7), (4, 8), (4, 9), (5, 7), (6, 8), (6, 9), (7, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3514_valid : lpqSparseCertificateCheck lpqOrder10Cert3514 = true := by
  decide +kernel

def lpqOrder10Cert3515 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10333,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3515_valid : lpqSparseCertificateCheck lpqOrder10Cert3515 = true := by
  decide +kernel

def lpqOrder10Cert3516 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10338,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3516_valid : lpqSparseCertificateCheck lpqOrder10Cert3516 = true := by
  decide +kernel

def lpqOrder10Cert3517 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10339,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3517_valid : lpqSparseCertificateCheck lpqOrder10Cert3517 = true := by
  decide +kernel

def lpqOrder10Cert3518 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10340,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3518_valid : lpqSparseCertificateCheck lpqOrder10Cert3518 = true := by
  decide +kernel

def lpqOrder10Cert3519 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10341,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3519_valid : lpqSparseCertificateCheck lpqOrder10Cert3519 = true := by
  decide +kernel

def lpqOrder10Cert3520 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10342,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3520_valid : lpqSparseCertificateCheck lpqOrder10Cert3520 = true := by
  decide +kernel

def lpqOrder10Cert3521 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10343,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3521_valid : lpqSparseCertificateCheck lpqOrder10Cert3521 = true := by
  decide +kernel

def lpqOrder10Cert3522 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10344,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3522_valid : lpqSparseCertificateCheck lpqOrder10Cert3522 = true := by
  decide +kernel

def lpqOrder10Cert3523 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10345,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3523_valid : lpqSparseCertificateCheck lpqOrder10Cert3523 = true := by
  decide +kernel

def lpqOrder10Cert3524 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10346,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3524_valid : lpqSparseCertificateCheck lpqOrder10Cert3524 = true := by
  decide +kernel

def lpqOrder10Cert3525 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10348,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  demands := [(1, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3525_valid : lpqSparseCertificateCheck lpqOrder10Cert3525 = true := by
  decide +kernel

def lpqOrder10Cert3526 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10349,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [(5, 8), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3526_valid : lpqSparseCertificateCheck lpqOrder10Cert3526 = true := by
  decide +kernel

def lpqOrder10Cert3527 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10350,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3527_valid : lpqSparseCertificateCheck lpqOrder10Cert3527 = true := by
  decide +kernel

end Erdos23
