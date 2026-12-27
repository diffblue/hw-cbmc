// The actual of a 'ref' argument that is not a variable or an element
// selected by constant indices is not synthesized (13.5.2).
module err_ref(input logic [7:0] a, input logic [1:0] i, output logic [7:0] y);
  logic [7:0] mem [0:3];
  task automatic inc(ref logic [7:0] r);
    r = r + 8'd1;
  endtask
  always_comb begin
    for (int k = 0; k < 4; k++) mem[k] = a;
    inc(mem[i]);
    y = mem[0];
  end
endmodule
