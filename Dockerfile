# Release container for the standalone CLI. Build with:
#   docker build -t architecture-check .
FROM ubuntu:24.04 AS build

ARG TARGETARCH

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
    bash ca-certificates curl git python3 \
    && rm -rf /var/lib/apt/lists/*

# Pinned elan v4.1.2 release assets + checksums.
RUN set -eux; \
    case "${TARGETARCH:-amd64}" in \
      amd64) asset="elan-x86_64-unknown-linux-gnu.tar.gz"; sum="f81c2e48c1588d4612cd2c8851947898a45ac8d72748a07dff3a5694f1cf589b" ;; \
      arm64) asset="elan-aarch64-unknown-linux-gnu.tar.gz"; sum="dd69d970f615ebe74e2a54cd193f8b7471d1d5facef624808f14f290dec8ee62" ;; \
      *) echo "unsupported TARGETARCH: ${TARGETARCH}" >&2; exit 1 ;; \
    esac; \
    curl -fsSL "https://github.com/leanprover/elan/releases/download/v4.1.2/${asset}" -o /tmp/elan.tar.gz; \
    echo "${sum}  /tmp/elan.tar.gz" | sha256sum -c -; \
    mkdir -p /tmp/elan-install; \
    tar -xzf /tmp/elan.tar.gz -C /tmp/elan-install; \
    /tmp/elan-install/elan-init -y --default-toolchain none --no-modify-path

ENV PATH="/root/.elan/bin:${PATH}"
WORKDIR /src
COPY architecture-lean ./architecture-lean
RUN cd architecture-lean && lake build architecture-check

FROM ubuntu:24.04

LABEL org.opencontainers.image.title="architecture-check" \
      org.opencontainers.image.description="Lean-verified architecture gate CLI" \
      org.opencontainers.image.source="https://github.com/ydnba-codes/verifiable-architecture" \
      org.opencontainers.image.url="https://github.com/ydnba-codes/verifiable-architecture" \
      org.opencontainers.image.licenses="LicenseRef-MITNC-1.0" \
      org.opencontainers.image.vendor="ydnba-codes"

RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates \
    && rm -rf /var/lib/apt/lists/*
COPY --from=build /src/architecture-lean/.lake/build/bin/architecture-check /usr/local/bin/architecture-check
USER 65532:65532
ENTRYPOINT ["architecture-check"]
