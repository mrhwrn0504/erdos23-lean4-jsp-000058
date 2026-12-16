module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3576 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10436,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3576_valid : lpqSparseCertificateCheck lpqOrder10Cert3576 = true := by
  decide +kernel

def lpqOrder10Cert3577 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10437,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3577_valid : lpqSparseCertificateCheck lpqOrder10Cert3577 = true := by
  decide +kernel

def lpqOrder10Cert3578 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10438,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3578_valid : lpqSparseCertificateCheck lpqOrder10Cert3578 = true := by
  decide +kernel

def lpqOrder10Cert3579 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10439,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3579_valid : lpqSparseCertificateCheck lpqOrder10Cert3579 = true := by
  decide +kernel

def lpqOrder10Cert3580 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10443,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3580_valid : lpqSparseCertificateCheck lpqOrder10Cert3580 = true := by
  decide +kernel

def lpqOrder10Cert3581 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10444,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3581_valid : lpqSparseCertificateCheck lpqOrder10Cert3581 = true := by
  decide +kernel

def lpqOrder10Cert3582 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10445,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3582_valid : lpqSparseCertificateCheck lpqOrder10Cert3582 = true := by
  decide +kernel

def lpqOrder10Cert3583 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10446,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3583_valid : lpqSparseCertificateCheck lpqOrder10Cert3583 = true := by
  decide +kernel

def lpqOrder10Cert3584 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10466,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3584_valid : lpqSparseCertificateCheck lpqOrder10Cert3584 = true := by
  decide +kernel

def lpqOrder10Cert3585 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10467,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3585_valid : lpqSparseCertificateCheck lpqOrder10Cert3585 = true := by
  decide +kernel

def lpqOrder10Cert3586 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10468,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3586_valid : lpqSparseCertificateCheck lpqOrder10Cert3586 = true := by
  decide +kernel

def lpqOrder10Cert3587 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10469,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3587_valid : lpqSparseCertificateCheck lpqOrder10Cert3587 = true := by
  decide +kernel

def lpqOrder10Cert3588 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10470,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3588_valid : lpqSparseCertificateCheck lpqOrder10Cert3588 = true := by
  decide +kernel

def lpqOrder10Cert3589 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10472,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(2, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3589_valid : lpqSparseCertificateCheck lpqOrder10Cert3589 = true := by
  decide +kernel

def lpqOrder10Cert3590 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10473,
  edges := [(0, 4), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 7), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3590_valid : lpqSparseCertificateCheck lpqOrder10Cert3590 = true := by
  decide +kernel

def lpqOrder10Cert3591 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10474,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3591_valid : lpqSparseCertificateCheck lpqOrder10Cert3591 = true := by
  decide +kernel

def lpqOrder10Cert3592 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10475,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3592_valid : lpqSparseCertificateCheck lpqOrder10Cert3592 = true := by
  decide +kernel

def lpqOrder10Cert3593 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10476,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3593_valid : lpqSparseCertificateCheck lpqOrder10Cert3593 = true := by
  decide +kernel

def lpqOrder10Cert3594 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10477,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3594_valid : lpqSparseCertificateCheck lpqOrder10Cert3594 = true := by
  decide +kernel

def lpqOrder10Cert3595 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10478,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3595_valid : lpqSparseCertificateCheck lpqOrder10Cert3595 = true := by
  decide +kernel

def lpqOrder10Cert3596 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10480,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3596_valid : lpqSparseCertificateCheck lpqOrder10Cert3596 = true := by
  decide +kernel

def lpqOrder10Cert3597 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10481,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3597_valid : lpqSparseCertificateCheck lpqOrder10Cert3597 = true := by
  decide +kernel

def lpqOrder10Cert3598 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10482,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3598_valid : lpqSparseCertificateCheck lpqOrder10Cert3598 = true := by
  decide +kernel

def lpqOrder10Cert3599 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10483,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3599_valid : lpqSparseCertificateCheck lpqOrder10Cert3599 = true := by
  decide +kernel

end Erdos23
