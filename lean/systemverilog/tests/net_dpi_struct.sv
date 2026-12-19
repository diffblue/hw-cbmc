// 6.7.1: a net of an unpacked structure type whose members are 4-state
// integral types or unpacked arrays of them; 35.5.6: an unpacked structure
// of DPI-passable types as an argument of an imported function.
module top (input logic a);
  typedef struct { logic x; logic [3:0] y; logic z [2]; } ns_t;
  typedef struct { ns_t inner; logic [1:0] w; } nn_t;
  wire ns_t w1;
  wire nn_t w2;
  assign w1.x = a;
  typedef struct { int i; byte b; bit [7:0] v; logic l [3]; } ds_t;
  typedef struct { ds_t d; shortint h; } dd_t;
  import "DPI-C" function void take(input ds_t a, output dd_t b);
endmodule
