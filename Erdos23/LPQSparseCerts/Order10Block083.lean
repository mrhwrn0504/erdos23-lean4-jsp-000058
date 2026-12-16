module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1992 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4878,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1992_valid : lpqSparseCertificateCheck lpqOrder10Cert1992 = true := by
  decide +kernel

def lpqOrder10Cert1993 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4881,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1993_valid : lpqSparseCertificateCheck lpqOrder10Cert1993 = true := by
  decide +kernel

def lpqOrder10Cert1994 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4882,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(2, ((49 : ℚ) / (2 : ℚ))), (16, ((49 : ℚ) / (2 : ℚ))), (18, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1994_valid : lpqSparseCertificateCheck lpqOrder10Cert1994 = true := by
  decide +kernel

def lpqOrder10Cert1995 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4883,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1995_valid : lpqSparseCertificateCheck lpqOrder10Cert1995 = true := by
  decide +kernel

def lpqOrder10Cert1996 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4884,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1996_valid : lpqSparseCertificateCheck lpqOrder10Cert1996 = true := by
  decide +kernel

def lpqOrder10Cert1997 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4885,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 5), (2, 4), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1997_valid : lpqSparseCertificateCheck lpqOrder10Cert1997 = true := by
  decide +kernel

def lpqOrder10Cert1998 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4886,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 4), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1998_valid : lpqSparseCertificateCheck lpqOrder10Cert1998 = true := by
  decide +kernel

def lpqOrder10Cert1999 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4887,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1999_valid : lpqSparseCertificateCheck lpqOrder10Cert1999 = true := by
  decide +kernel

def lpqOrder10Cert2000 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4889,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2000_valid : lpqSparseCertificateCheck lpqOrder10Cert2000 = true := by
  decide +kernel

def lpqOrder10Cert2001 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4890,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2001_valid : lpqSparseCertificateCheck lpqOrder10Cert2001 = true := by
  decide +kernel

def lpqOrder10Cert2002 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4891,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [(2, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2002_valid : lpqSparseCertificateCheck lpqOrder10Cert2002 = true := by
  decide +kernel

def lpqOrder10Cert2003 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4892,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2003_valid : lpqSparseCertificateCheck lpqOrder10Cert2003 = true := by
  decide +kernel

def lpqOrder10Cert2004 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4893,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2004_valid : lpqSparseCertificateCheck lpqOrder10Cert2004 = true := by
  decide +kernel

def lpqOrder10Cert2005 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4897,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2005_valid : lpqSparseCertificateCheck lpqOrder10Cert2005 = true := by
  decide +kernel

def lpqOrder10Cert2006 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4898,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2006_valid : lpqSparseCertificateCheck lpqOrder10Cert2006 = true := by
  decide +kernel

def lpqOrder10Cert2007 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4899,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2007_valid : lpqSparseCertificateCheck lpqOrder10Cert2007 = true := by
  decide +kernel

def lpqOrder10Cert2008 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4900,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2008_valid : lpqSparseCertificateCheck lpqOrder10Cert2008 = true := by
  decide +kernel

def lpqOrder10Cert2009 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4901,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2009_valid : lpqSparseCertificateCheck lpqOrder10Cert2009 = true := by
  decide +kernel

def lpqOrder10Cert2010 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4902,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2010_valid : lpqSparseCertificateCheck lpqOrder10Cert2010 = true := by
  decide +kernel

def lpqOrder10Cert2011 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4903,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2011_valid : lpqSparseCertificateCheck lpqOrder10Cert2011 = true := by
  decide +kernel

def lpqOrder10Cert2012 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4905,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2012_valid : lpqSparseCertificateCheck lpqOrder10Cert2012 = true := by
  decide +kernel

def lpqOrder10Cert2013 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4906,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2013_valid : lpqSparseCertificateCheck lpqOrder10Cert2013 = true := by
  decide +kernel

def lpqOrder10Cert2014 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4907,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2014_valid : lpqSparseCertificateCheck lpqOrder10Cert2014 = true := by
  decide +kernel

def lpqOrder10Cert2015 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4908,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2015_valid : lpqSparseCertificateCheck lpqOrder10Cert2015 = true := by
  decide +kernel

end Erdos23
