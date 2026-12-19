// let declarations (11.12)
package pex_gen9_common_expressions;
  let valid_arb(request, valid, override) = |(request & valid) || override;
  localparam int W = 4;
  let wide(x) = x + W;
endpackage

let unit_and(a, b) = a & b;

module let_m(input logic clock);
  import pex_gen9_common_expressions::*;
  logic clk, a, b;
  logic p, q, r;
  wire [1:0] req;
  wire [1:0] vld;
  logic ovr;
  logic [15:0] sig1;
  logic [3:0] sig2;
  logic [15:0] a16, b16;
  logic c, d;
  typedef bit [15:0] bits;

  // with formal arguments and a default value
  let eq(x, y = b) = x == y;
  // without arguments
  let tmp = a && b;
  let at_least_two(sig, rst = 1'b0) = rst || ($countones(sig) >= 2);
  let mult(x, y) = ($bits(x) + $bits(y))'(x * y);
  // typed formals: the actuals are cast (11.12)
  let ones_match(bits x, y) = x == y;
  let same(logic x, y) = x === y;
  // in a constant expression
  let twice(n) = 2 * n;
  localparam int P = twice(3);
  logic [twice(4)-1:0] eight;
  // sampled value functions
  let p1(x) = $past(x);

  a1: assert property (@(posedge clk) eq(p, q));
  always_comb begin
    a2: assert (eq(r));
    a3: assert (tmp);
    q1: assert (at_least_two(sig1));
    q2: assert (at_least_two(~sig2));
    a4: assert (ones_match(a16, b16));
  end

  property toggles(bit x, y);
    same(x, y) |=> !same(x, y);
  endproperty
  a5: assert property (@(posedge clock) toggles(c, d));
  a6: assert property (@(posedge clock) p1(a));

  // let in a sequence (16.8)
  let xab = a || b;
  sequence s;
    xab ##1 b;
  endsequence
  a7: assert property (@(posedge clk) s);

  logic [31:0] m;
  logic arb;
  initial begin
    m = mult(sig1, sig2);
    arb = valid_arb(.request(req), .valid(vld), .override(ovr));
    m = wide(m) + unit_and(m, 32'hff) + P + eight;
  end

  // declarative context binding: y is the module-level x
  logic x = 1'b1;
  let y = x;
  always_comb begin
    bit x = 1'b0;
    b = a | y;
  end

  // in a block, a subroutine and a generate block
  function automatic int f(int v);
    let sq(k) = k * k;
    return sq(v);
  endfunction
  wire [2:0] cw;
  wire [5:0] dw;
  for (genvar i = 0; i < 3; i++) begin : L0
    if (i != 1) begin : L1
      let my_let(z) = !z || b && cw[i];
      assign dw[2*i] = my_let(a);
    end
  end
  initial begin
    let inc(v) = v + 1;
    m = inc(f(3));
  end
endmodule
