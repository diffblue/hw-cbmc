// An always_latch procedure that reads variables that it writes: before
// the procedure writes them, it reads their values in the previous state
// (held), as it does not wake up on its own writes (1800-2017 9.2.2.2.1,
// 9.2.2.3).
// The slice q[1] is written by another procedure, and read with its
// current value (sig).
module latch_held(input logic en, input logic [3:0] d,
                  output logic [3:0] old, output logic [3:0] cnt,
                  output logic [1:0] q);
  always_latch
    if (en) begin
      old = cnt;
      cnt = cnt + d;
    end
  always_latch if (en) q[1] = d[0];
  always_latch if (en) q[0] = q[1] ^ q[0];
endmodule
