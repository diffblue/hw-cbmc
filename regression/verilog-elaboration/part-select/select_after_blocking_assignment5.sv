module main(input clk, input [7:0] b, input [2:0] i, input c);

  // The same select of the same value, for vectors and packed arrays that
  // only differ in the declared range.  These select different bits
  // (1800-2017 7.4.5, 11.5.1).
  logic [0:7] ascending;
  logic [7:0] descending;
  logic [4:1][1:0] descending_array;
  logic [1:4][1:0] ascending_array;
  logic r;
  logic [1:0] r_array;

  always_comb
    if(c) begin
      ascending = b;
      r = ascending[i];
    end
    else begin
      descending = b;
      r = descending[i];
    end

  always_comb
    if(c) begin
      ascending_array = b;
      r_array = ascending_array[i[1:0] + 3'd1];
    end
    else begin
      descending_array = b;
      r_array = descending_array[i[1:0] + 3'd1];
    end

  // constants, partially out of range; bits out of range are 0
  bit [0:7] ascending_constant;
  bit [7:0] descending_constant;
  bit [3:0] r_ascending, r_descending;

  always_comb begin
    ascending_constant = 'h5a;
    descending_constant = 'h5a;
    r_ascending = ascending_constant[6 +: 4];
    r_descending = descending_constant[6 +: 4];
  end

  p0: assert property (@(posedge clk) r == (c ? b[7 - i] : b[i]));
  p1: assert property (@(posedge clk)
    r_array == (c ? b[2 * (3 - i[1:0]) +: 2] : b[2 * i[1:0] +: 2]));
  p2: assert property (@(posedge clk) r_ascending == 4'b1000);
  p3: assert property (@(posedge clk) r_descending == 4'b0001);
  p4: assert property (@(posedge clk) r == b[i]);

endmodule
