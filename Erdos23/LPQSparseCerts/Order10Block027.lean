module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0648 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1951,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  demands := [(2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0648_valid : lpqSparseCertificateCheck lpqOrder10Cert0648 = true := by
  decide +kernel

def lpqOrder10Cert0649 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1952,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(152, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0649_valid : lpqSparseCertificateCheck lpqOrder10Cert0649 = true := by
  decide +kernel

def lpqOrder10Cert0650 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1953,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0650_valid : lpqSparseCertificateCheck lpqOrder10Cert0650 = true := by
  decide +kernel

def lpqOrder10Cert0651 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1954,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0651_valid : lpqSparseCertificateCheck lpqOrder10Cert0651 = true := by
  decide +kernel

def lpqOrder10Cert0652 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1955,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0652_valid : lpqSparseCertificateCheck lpqOrder10Cert0652 = true := by
  decide +kernel

def lpqOrder10Cert0653 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1967,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  demands := [(1, 8), (2, 8), (4, 5), (4, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(136, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0653_valid : lpqSparseCertificateCheck lpqOrder10Cert0653 = true := by
  decide +kernel

def lpqOrder10Cert0654 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1969,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (7, 8), (7, 9)],
  demands := [(1, 6), (2, 6), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0654_valid : lpqSparseCertificateCheck lpqOrder10Cert0654 = true := by
  decide +kernel

def lpqOrder10Cert0655 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1971,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0655_valid : lpqSparseCertificateCheck lpqOrder10Cert0655 = true := by
  decide +kernel

def lpqOrder10Cert0656 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1974,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0656_valid : lpqSparseCertificateCheck lpqOrder10Cert0656 = true := by
  decide +kernel

def lpqOrder10Cert0657 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1975,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0657_valid : lpqSparseCertificateCheck lpqOrder10Cert0657 = true := by
  decide +kernel

def lpqOrder10Cert0658 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1976,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0658_valid : lpqSparseCertificateCheck lpqOrder10Cert0658 = true := by
  decide +kernel

def lpqOrder10Cert0659 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1977,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0659_valid : lpqSparseCertificateCheck lpqOrder10Cert0659 = true := by
  decide +kernel

def lpqOrder10Cert0660 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1978,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0660_valid : lpqSparseCertificateCheck lpqOrder10Cert0660 = true := by
  decide +kernel

def lpqOrder10Cert0661 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1988,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0661_valid : lpqSparseCertificateCheck lpqOrder10Cert0661 = true := by
  decide +kernel

def lpqOrder10Cert0662 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1993,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0662_valid : lpqSparseCertificateCheck lpqOrder10Cert0662 = true := by
  decide +kernel

def lpqOrder10Cert0663 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1994,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (18, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0663_valid : lpqSparseCertificateCheck lpqOrder10Cert0663 = true := by
  decide +kernel

def lpqOrder10Cert0664 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1995,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 5), (2, 5), (4, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(203, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0664_valid : lpqSparseCertificateCheck lpqOrder10Cert0664 = true := by
  decide +kernel

def lpqOrder10Cert0665 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1996,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0665_valid : lpqSparseCertificateCheck lpqOrder10Cert0665 = true := by
  decide +kernel

def lpqOrder10Cert0666 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1997,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 5), (6, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0666_valid : lpqSparseCertificateCheck lpqOrder10Cert0666 = true := by
  decide +kernel

def lpqOrder10Cert0667 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1998,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0667_valid : lpqSparseCertificateCheck lpqOrder10Cert0667 = true := by
  decide +kernel

def lpqOrder10Cert0668 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2009,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0668_valid : lpqSparseCertificateCheck lpqOrder10Cert0668 = true := by
  decide +kernel

def lpqOrder10Cert0669 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2012,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (2, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(40, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0669_valid : lpqSparseCertificateCheck lpqOrder10Cert0669 = true := by
  decide +kernel

def lpqOrder10Cert0670 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2013,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0670_valid : lpqSparseCertificateCheck lpqOrder10Cert0670 = true := by
  decide +kernel

def lpqOrder10Cert0671 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2014,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (2, 3), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0671_valid : lpqSparseCertificateCheck lpqOrder10Cert0671 = true := by
  decide +kernel

end Erdos23
