// Covergroups: the examples of 19.5.4 (wildcard bins) and the rules for
// values with x and z of 19.5.3, 19.5.4 and 19.5.7.
module top;
  logic [3:0] v;
  logic [1:0] t;

  covergroup cg with function sample();
    cv : coverpoint v {
      // 19.5.4: incremented when the sampled value is between 12 and 15
      wildcard bins g12_15 = { 4'b11?? };
      // a separate bin for each of 1100, 1101, 1110, 1111
      wildcard bins g12_15_array[] = { 4'b11?? };
      // x and z are wildcards too: 0, 2, 8, 10
      wildcard bins xz[] = { 4'bx0z0 };
      // 19.5.7: in a wildcard range, a bound stands for its lowest or
      // highest value: [4'b0100 : 4'b0111]
      wildcard bins rng = { [4'b01?0 : 4'b01?1] };
      // 19.5.7 b) 3): not a wildcard bin: a value with x or z is not a
      // value of the bins, with a warning; nox has the value 1 only
      bins nox = { 4'b00x1, 1 };
      // the sampled values that are in no bin, also those with x or z
      bins others[] = default;
    }
    ct : coverpoint t {
      // 19.5.4: incremented for 00=>10, 00=>11, 01=>10, 01=>11
      wildcard bins T0_3 = (2'b0x => 2'b1x);
      // a bin for each of the four transitions
      wildcard bins T0_3_array[] = (2'b0x => 2'b1x);
    }
  endgroup

  cg g = new;

  task automatic put(logic [3:0] x, logic [1:0] y);
    v = x; t = y; g.sample();
  endtask

  initial begin
    put(4'b1101, 2'b00);    // g12_15, g12_15_array[13]
    put(4'b11x1, 2'b11);    // 19.5.4: a sampled value with x is in no
                            // wildcard bin: others['b11x1]; 00=>11
    put(4'b1000, 2'b01);    // xz[8]
    put(4'b0110, 2'b10);    // rng; 01=>10
    put(4'b0001, 2'b1x);    // nox
    put(4'b00x1, 2'b10);    // not nox: others['b00x1]; 1x=>10 is in no bin
    put(4'b0011, 2'b00);    // others[3]
  end
endmodule
