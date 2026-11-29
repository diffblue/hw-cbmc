-- IEEE 1076-2008 6.4.2.3: the subtype indication of a signal declaration
-- shall denote a constrained subtype (likewise 1076-1993 4.3.1.2);
-- unlike for constants, the initial value does not supply the
-- constraint.
entity signal_unconstrained_initial is
end;
architecture rtl of signal_unconstrained_initial is
  signal s : bit_vector := "00"; -- illegal: unconstrained
begin
end;
