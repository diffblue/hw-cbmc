// The values after loops that are left by break or continue
// (1800-2017 12.8): the paths through the break statements, the path
// that falls through, and the paths through an if statement one of
// whose branches ends in break.
module main #(parameter N = 8)(
  input [N-1:0] req,
  input [N-1:0] stop,
  input c);

  // break in the then-branch; the else-branch reaches the end of the if
  reg [N-1:0] low, skipped;
  reg [7:0] count;

  always_comb begin
    low = 0;
    skipped = 0;
    count = 0;
    for (int k = 0; k < N; k++) begin
      if (req[k]) begin
        low[k] = 1;
        break;
      end else
        skipped[k] = 1;
      count = count + 1;
    end
  end

  // break in the else-branch
  reg [N-1:0] low2;

  always_comb begin
    low2 = 0;
    for (int k = 0; k < N; k++)
      if (!req[k])
        ;
      else begin
        low2[k] = 1;
        break;
      end
  end

  // continue and break
  reg [N-1:0] upto;

  always_comb begin
    upto = 0;
    for (int k = 0; k < N; k++) begin
      if (!req[k]) continue;
      if (stop[k]) break;
      upto[k] = 1;
    end
  end

  // an if/else around loops that end in break
  reg [N-1:0] pick;

  always_comb begin
    pick = 0;
    if (c) begin
      for (int k = 0; k < N; k++)
        if (req[k]) begin
          pick[k] = 1;
          break;
        end
    end else begin
      for (int k = N - 1; k >= 0; k--)
        if (req[k]) begin
          pick[k] = 1;
          break;
        end
    end
  end

  // the lowest bit of req that is set, and the bits below it
  wire [N-1:0] lowest = req & (~req + 1);
  wire [N-1:0] below = req == 0 ? ~0 : lowest - 1;

  // the lowest bit that is set in both req and stop
  wire [N-1:0] both = req & stop;
  wire [N-1:0] first_stop = both & (~both + 1);

  p0: assert property (low == lowest && skipped == below);
  p1: assert property (req == 0 ? count == N : lowest == 1 << count);
  p2: assert property (low2 == lowest);
  p3: assert property (upto == (req & ~stop & (both == 0 ? ~0 : first_stop - 1)));
  p4: assert property (c -> pick == lowest);
  p5: assert property (!c && req != 0 -> $onehot(pick) && (pick & req) != 0 &&
                       (req & ~((pick << 1) - 1)) == 0);
  p6: assert property (!c && req == 0 -> pick == 0);

  // without the break statements
  p7: assert property (low == req);
  p8: assert property (upto == (req & ~stop));

endmodule
