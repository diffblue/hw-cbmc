// 6.7.1: each member of an unpacked structure that is the data type of a
// net shall have a valid data type for a net (a 4-state integral type);
// int is a 2-state type.
module top;
  typedef struct { logic a; int b; } s_t;
  wire s_t w;
endmodule
