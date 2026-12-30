module main(input clk, input [2:0] request);

  // arbiter with fixed priority
  wire [2:0] grant;
  assign grant[0] = request[0];
  assign grant[1] = request[1] && !request[0];
  assign grant[2] = request[2] && !request[1] && !request[0];

  p0: assert property (@(posedge clk) request != 0 |-> $onehot(grant));

  // The covergroup is sampled when the antecedent of the assertion holds, to
  // show that the assertion is checked in the interesting cases.
  covergroup cg @(posedge clk iff request != 0);
    cp_count: coverpoint $countones(request) {
      bins none = {0};              // cannot be covered
      bins number[] = {[1:3]};      // covered
    }
    cp_grant: coverpoint grant {
      bins to[] = {1, 2, 4};        // covered
      bins several = {3, [5:7]};    // cannot be covered
    }
    count_x_grant: cross cp_count, cp_grant {
      // three requests, and the grant goes to the lowest priority
      bins starved = binsof(cp_count) intersect {3} &&
                     binsof(cp_grant) intersect {4};
      // two requests, and the grant goes to the middle one
      bins middle = binsof(cp_count) intersect {2} &&
                    binsof(cp_grant) intersect {2};
      ignore_bins others = !binsof(cp_count) intersect {[2:3]} ||
                           binsof(cp_grant.several) ||
                           binsof(cp_grant) intersect {1} ||
                           (binsof(cp_count) intersect {2} &&
                            binsof(cp_grant) intersect {4}) ||
                           (binsof(cp_count) intersect {3} &&
                            binsof(cp_grant) intersect {2});
    }
  endgroup

  cg c = new;

endmodule
