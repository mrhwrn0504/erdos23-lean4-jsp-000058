module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3528 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10351,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3528_valid : lpqSparseCertificateCheck lpqOrder10Cert3528 = true := by
  decide +kernel

def lpqOrder10Cert3529 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10352,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3529_valid : lpqSparseCertificateCheck lpqOrder10Cert3529 = true := by
  decide +kernel

def lpqOrder10Cert3530 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10353,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3530_valid : lpqSparseCertificateCheck lpqOrder10Cert3530 = true := by
  decide +kernel

def lpqOrder10Cert3531 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10356,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  demands := [(1, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3531_valid : lpqSparseCertificateCheck lpqOrder10Cert3531 = true := by
  decide +kernel

def lpqOrder10Cert3532 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10357,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3532_valid : lpqSparseCertificateCheck lpqOrder10Cert3532 = true := by
  decide +kernel

def lpqOrder10Cert3533 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10358,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 4), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3533_valid : lpqSparseCertificateCheck lpqOrder10Cert3533 = true := by
  decide +kernel

def lpqOrder10Cert3534 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10359,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3534_valid : lpqSparseCertificateCheck lpqOrder10Cert3534 = true := by
  decide +kernel

def lpqOrder10Cert3535 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10360,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 6), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(36, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3535_valid : lpqSparseCertificateCheck lpqOrder10Cert3535 = true := by
  decide +kernel

def lpqOrder10Cert3536 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10361,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3536_valid : lpqSparseCertificateCheck lpqOrder10Cert3536 = true := by
  decide +kernel

def lpqOrder10Cert3537 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10364,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3537_valid : lpqSparseCertificateCheck lpqOrder10Cert3537 = true := by
  decide +kernel

def lpqOrder10Cert3538 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10365,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3538_valid : lpqSparseCertificateCheck lpqOrder10Cert3538 = true := by
  decide +kernel

def lpqOrder10Cert3539 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10366,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3539_valid : lpqSparseCertificateCheck lpqOrder10Cert3539 = true := by
  decide +kernel

def lpqOrder10Cert3540 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10367,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3540_valid : lpqSparseCertificateCheck lpqOrder10Cert3540 = true := by
  decide +kernel

def lpqOrder10Cert3541 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10368,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3541_valid : lpqSparseCertificateCheck lpqOrder10Cert3541 = true := by
  decide +kernel

def lpqOrder10Cert3542 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10382,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3542_valid : lpqSparseCertificateCheck lpqOrder10Cert3542 = true := by
  decide +kernel

def lpqOrder10Cert3543 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10383,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3543_valid : lpqSparseCertificateCheck lpqOrder10Cert3543 = true := by
  decide +kernel

def lpqOrder10Cert3544 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10384,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3544_valid : lpqSparseCertificateCheck lpqOrder10Cert3544 = true := by
  decide +kernel

def lpqOrder10Cert3545 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10385,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3545_valid : lpqSparseCertificateCheck lpqOrder10Cert3545 = true := by
  decide +kernel

def lpqOrder10Cert3546 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10387,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3546_valid : lpqSparseCertificateCheck lpqOrder10Cert3546 = true := by
  decide +kernel

def lpqOrder10Cert3547 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10388,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 8), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3547_valid : lpqSparseCertificateCheck lpqOrder10Cert3547 = true := by
  decide +kernel

def lpqOrder10Cert3548 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10389,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3548_valid : lpqSparseCertificateCheck lpqOrder10Cert3548 = true := by
  decide +kernel

def lpqOrder10Cert3549 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10390,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3549_valid : lpqSparseCertificateCheck lpqOrder10Cert3549 = true := by
  decide +kernel

def lpqOrder10Cert3550 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10391,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3550_valid : lpqSparseCertificateCheck lpqOrder10Cert3550 = true := by
  decide +kernel

def lpqOrder10Cert3551 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10392,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3551_valid : lpqSparseCertificateCheck lpqOrder10Cert3551 = true := by
  decide +kernel

end Erdos23
