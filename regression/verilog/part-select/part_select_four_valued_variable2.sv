module main(input clk, input [3:0] a, input [1:0] i);

  // Part-selects of a variable that is assigned a value with x and z bits
  // in the same always_comb block (1800-2017 11.5.1). The value reaches
  // an indexed part-select with a variable base, and a part-select that
  // is partly out of range.
  logic [7:0] v;
  logic [0:7] u;
  logic k0, k1, k2, k3, k4, k5;

  always_comb begin
    v = {a, 4'bx0z1};
    u = {a, 4'bx0z1};
    k0 = v[i[0]*4 +: 4] === (i[0] ? a : 4'bx0z1);
    k1 = v[i +: 4] === (i == 0 ? 4'bx0z1 : i == 1 ? {a[0], 3'bx0z} :
                        i == 2 ? {a[1:0], 2'bx0} : {a[2:0], 1'bx});
    k2 = v[i+3 -: 4] === v[i +: 4];
    k3 = v[9:6] === {2'bxx, a[3:2]};
    k4 = u[i +: 4] === (i == 0 ? a : i == 1 ? {a[2:0], 1'bx} :
                        i == 2 ? {a[1:0], 2'bx0} : {a[0], 3'bx0z});
    k5 = v[i +: 4] === 4'b0011;
  end

  p0: assert property (@(posedge clk) k0);
  p1: assert property (@(posedge clk) k1);
  p2: assert property (@(posedge clk) k2);
  p3: assert property (@(posedge clk) k3);
  p4: assert property (@(posedge clk) k4);

  // an x bit is not read as 0
  n0: assert property (@(posedge clk) i == 0 |-> k5);

endmodule
