-- IEEE 1076-2008 6.4.2.3: it is an error if, after the elaboration of a
-- description, a signal has multiple sources and it is not a resolved
-- signal (likewise 1076-1993 4.3.1.2); bit is not resolved. The LRM
-- places the check at elaboration, but two concurrent assignments to
-- the same signal within one architecture are decidable statically.
entity multiple_drivers is
  port(a, b : in bit; o : out bit);
end;
architecture rtl of multiple_drivers is
begin
  o <= a;
  o <= b; -- illegal: second source for the unresolved signal o
end;
