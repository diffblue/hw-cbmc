// 35.5.6: the formal arguments of an imported subroutine have C-compatible
// types; a class handle, also as a member of an unpacked structure, is not
// one of them.
class c;
endclass
module top;
  typedef struct { int a; c h; } s_t;
  import "DPI-C" function void take(input s_t x);
endmodule
