// A memory (unpacked array) with a variable-index write and read: the
// elements become signals mem[0] .. mem[3]; reads use an array mux.
module memory(input logic clk, we, input logic [1:0] wa, ra, input logic [7:0] wd,
              output logic [7:0] rd);
  logic [7:0] mem [0:3];
  always_ff @(posedge clk)
    if (we) mem[wa] <= wd;
  assign rd = mem[ra];
endmodule
