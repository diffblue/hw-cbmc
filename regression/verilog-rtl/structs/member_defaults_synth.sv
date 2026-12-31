// Default member values of unpacked structures (1800-2017 7.2.2) are
// initial values of variables without an initializer, and the values of
// automatic variables at each entry
typedef struct { bit [3:0] lo = 5; bit [3:0] hi; } t;

module child #(parameter D = 1)(input clk, output t o);
  typedef struct { bit [3:0] v = D + 1; } d_t;
  d_t r;
  always_ff @(posedge clk) begin r.v <= r.v + 1; o.hi <= r.v; end
endmodule

module main(input clk, input [3:0] a, output [3:0] y, z, f, w);
  t x, over = '{1, 2}, c;
  t arr[2];
  child #(6) i_child(clk, c);

  function automatic bit [3:0] add(bit [3:0] n);
    t l;
    return l.lo + n;
  endfunction

  always_ff @(posedge clk) begin
    x.lo <= x.lo + a;
    over.lo <= over.lo + a;
    arr[1].lo <= arr[1].lo + x.lo;
  end
  assign y = x.lo ^ over.lo, z = arr[1].lo, f = add(a), w = c.lo ^ c.hi;
endmodule
