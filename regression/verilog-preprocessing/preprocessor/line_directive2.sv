// The file name and line number of `line apply to error messages, and
// do not affect the search for include files.
`line 10 "elsewhere/orig.v" 1
`include "include_file2.vh"
`ifdef NOT_DEFINED
`line 0 "ignored" 7
`endif
`undefined_macro
