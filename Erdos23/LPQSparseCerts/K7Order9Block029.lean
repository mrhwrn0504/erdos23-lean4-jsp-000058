module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0696 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1811,
  edges := [(0, 4), (1, 2), (1, 7), (1, 8), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0696_valid : lpqSparseCertificateCheck lpqK7Order9Cert0696 = true := by
  decide +kernel

def lpqK7Order9Cert0697 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1819,
  edges := [(0, 8), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 7), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0697_valid : lpqSparseCertificateCheck lpqK7Order9Cert0697 = true := by
  decide +kernel

def lpqK7Order9Cert0698 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1820,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0698_valid : lpqSparseCertificateCheck lpqK7Order9Cert0698 = true := by
  decide +kernel

def lpqK7Order9Cert0699 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1827,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0699_valid : lpqSparseCertificateCheck lpqK7Order9Cert0699 = true := by
  decide +kernel

def lpqK7Order9Cert0700 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1833,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0700_valid : lpqSparseCertificateCheck lpqK7Order9Cert0700 = true := by
  decide +kernel

def lpqK7Order9Cert0701 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1835,
  edges := [(0, 7), (0, 8), (1, 2), (1, 4), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0701_valid : lpqSparseCertificateCheck lpqK7Order9Cert0701 = true := by
  decide +kernel

def lpqK7Order9Cert0702 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1836,
  edges := [(0, 2), (1, 2), (1, 6), (1, 7), (1, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 3), (0, 4), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0702_valid : lpqSparseCertificateCheck lpqK7Order9Cert0702 = true := by
  decide +kernel

def lpqK7Order9Cert0703 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1837,
  edges := [(0, 1), (1, 4), (1, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0703_valid : lpqSparseCertificateCheck lpqK7Order9Cert0703 = true := by
  decide +kernel

def lpqK7Order9Cert0704 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1839,
  edges := [(0, 6), (0, 7), (0, 8), (1, 2), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0704_valid : lpqSparseCertificateCheck lpqK7Order9Cert0704 = true := by
  decide +kernel

def lpqK7Order9Cert0705 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1842,
  edges := [(0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)],
  demands := [(0, 5), (0, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(62, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0705_valid : lpqSparseCertificateCheck lpqK7Order9Cert0705 = true := by
  decide +kernel

def lpqK7Order9Cert0706 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1843,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  demands := [(1, 3), (1, 4), (2, 3), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0706_valid : lpqSparseCertificateCheck lpqK7Order9Cert0706 = true := by
  decide +kernel

def lpqK7Order9Cert0707 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1844,
  edges := [(0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0707_valid : lpqSparseCertificateCheck lpqK7Order9Cert0707 = true := by
  decide +kernel

def lpqK7Order9Cert0708 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1845,
  edges := [(0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0708_valid : lpqSparseCertificateCheck lpqK7Order9Cert0708 = true := by
  decide +kernel

def lpqK7Order9Cert0709 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1848,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0709_valid : lpqSparseCertificateCheck lpqK7Order9Cert0709 = true := by
  decide +kernel

def lpqK7Order9Cert0710 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1851,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0710_valid : lpqSparseCertificateCheck lpqK7Order9Cert0710 = true := by
  decide +kernel

def lpqK7Order9Cert0711 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1853,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 4), (2, 7), (3, 4), (3, 6), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 3), (1, 2), (4, 8)],
  weights := [25, 25, 25],
  dualCuts := [(14, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0711_valid : lpqSparseCertificateCheck lpqK7Order9Cert0711 = true := by
  decide +kernel

def lpqK7Order9Cert0712 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1854,
  edges := [(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5), (4, 8), (5, 8), (6, 8), (7, 8)],
  demands := [(0, 3), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0712_valid : lpqSparseCertificateCheck lpqK7Order9Cert0712 = true := by
  decide +kernel

def lpqK7Order9Cert0713 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1856,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 7)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0713_valid : lpqSparseCertificateCheck lpqK7Order9Cert0713 = true := by
  decide +kernel

def lpqK7Order9Cert0714 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1857,
  edges := [(0, 6), (0, 8), (1, 5), (1, 8), (2, 4), (2, 6), (3, 4), (3, 5), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0714_valid : lpqSparseCertificateCheck lpqK7Order9Cert0714 = true := by
  decide +kernel

def lpqK7Order9Cert0715 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1859,
  edges := [(0, 5), (0, 6), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(3, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0715_valid : lpqSparseCertificateCheck lpqK7Order9Cert0715 = true := by
  decide +kernel

def lpqK7Order9Cert0716 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1863,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (3, 7), (3, 8), (4, 5), (4, 7), (4, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0716_valid : lpqSparseCertificateCheck lpqK7Order9Cert0716 = true := by
  decide +kernel

def lpqK7Order9Cert0717 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1868,
  edges := [(0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0717_valid : lpqSparseCertificateCheck lpqK7Order9Cert0717 = true := by
  decide +kernel

def lpqK7Order9Cert0718 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1870,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0718_valid : lpqSparseCertificateCheck lpqK7Order9Cert0718 = true := by
  decide +kernel

def lpqK7Order9Cert0719 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1871,
  edges := [(0, 5), (0, 8), (1, 4), (1, 7), (2, 5), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0719_valid : lpqSparseCertificateCheck lpqK7Order9Cert0719 = true := by
  decide +kernel

end Erdos23
